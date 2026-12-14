"""Render both benchmark tables and the README excerpt from a completed run."""

import argparse
import json
from pathlib import Path
from statistics import median

SYSTEMS = {"ia": "IntervalArithmetic.jl", "kv": "kv"}
METHODS = {
    "Direct": "Direct entrywise",
    "Norm": "Entrywise with `norm_num`",
    "DotDense": "Explicit term bounds",
    "DotPacked": "Packed signed",
}
TITLE = "### Interval matrix product benchmarks"


def validate(data):
    env = data["environment"]
    if len(env["affinity"]) != 1 or any(
        env[k] != 1 for k in ("workers", "julia_threads", "blas_threads", "ia_blas_threads")
    ):
        raise ValueError("unexpected thread count")
    numerical = {r["n"]: r["outputs"] for r in data["numerical"]}
    if set(numerical) != {2, 3, 4, 8, 16, 32, 64, 128}:
        raise ValueError("incomplete numerical series")
    for outputs in numerical.values():
        for k in SYSTEMS:
            if k not in outputs:
                if k + "_skip" not in env:
                    raise ValueError("missing " + k)
                continue
            m = outputs[k]
            if (
                len(m["samples_s"]) != 9
                or median(m["samples_s"]) != m["median_s"]
                or m["identical_ia"] != (m["sha256"] == outputs["ia"]["sha256"])
            ):
                raise ValueError(f"inconsistent samples or comparison for {k}")
    rows = {(p["n"], p["module"]): p for p in data["proofs"]}
    expected = {(n, m) for n in (2, 3, 4, 8) for m in METHODS}
    expected.update((8, k.capitalize() + "Packed") for k in SYSTEMS if k in numerical[8])
    expected.update([(64, "IaPacked"), (128, "IaPacked")])
    if set(rows) != expected or len(rows) != len(data["proofs"]):
        raise ValueError("missing or duplicate cases")
    for row in data["proofs"] + data["audits"]:
        n, m = row["n"], row["module"]
        if m == "Norm" and row["status"] == "timeout":
            continue
        if row["status"] != "ok" or min(row["build_s"], row["replay_s"]) <= 0:
            raise ValueError("incomplete verification")
        if not row["axioms"] or any(
            set(s.replace(",", " ").split()) != {"propext", "Classical.choice", "Quot.sound"}
            for s in row["axioms"]
        ):
            raise ValueError("unexpected axiom set")
        if m.endswith("Packed") and row["endpoints_compared"] != 6 * n * n:
            raise ValueError("endpoint count")
        if m in METHODS and row["output"] != "dot":
            raise ValueError("different output")
        if (
            n <= 8
            and m != "Compare"
            and not any(
                a["n"] == n and a["output"] == row["output"] and m in a["checked"]
                for a in data["audits"]
            )
        ):
            raise ValueError("missing Lean equivalence check")
    for r in data["formula"]:
        if (
            r["status"] != "ok"
            or r["method"] != "midpoint"
            or r["axioms"] != "[propext, Classical.choice, Quot.sound]"
        ):
            raise ValueError("missing verified midpoint formula")
        for tag, k in (("lean", "lean_s"), ("kernel", "replay_s")):
            if round(sum(r[tag + "_samples_s"]), 2) != float(r[k]):
                raise ValueError("inconsistent formula timing")
    return numerical, rows


def table(header, rows):
    def line(cells):
        return "| " + " | ".join(map(str, cells)) + " |"

    return "\n".join([line(header), line(["---"] + ["---:"] * (len(header) - 1)), *map(line, rows)])


def numeric(outputs, n, versions):
    for k, name in SYSTEMS.items():
        if k not in outputs:
            yield [name, "—", n, "—", "—", "—", "—"]
            continue
        r = outputs[k]
        yield [
            name,
            versions[k],
            n,
            f"{r['median_s'] * 1000:.6g}",
            f"{r['max_width']:.6g}",
            f"{r['width_ratio']:.6f}",
            "yes" if r["identical_ia"] else "no",
        ]


def times(r):
    if r["status"] == "timeout":
        return [f"&gt;{r['timeout_s']}", "—"]
    return [f"{r['build_s']:.2f}", f"{r['replay_s']:.2f}"]


def render(data, raw, full=False):
    num, rows = validate(data)
    e = data["environment"]
    versions = {"ia": e["ia"], "kv": e.get("kv_release")}
    header = [
        "Library",
        "Version",
        "$n$",
        "Compute (ms)",
        "Max width",
        "Width ratio",
        "Same bits as Julia?",
    ]
    systems = table(
        header, [r for n in sorted(num) if full or n == 128 for r in numeric(num[n], n, versions)]
    )
    a, b = rows[8, "DotDense"], rows[8, "DotPacked"]
    skip = " ".join(
        f"{name} was unmeasured ({e[k + '_skip']})." for k, name in SYSTEMS.items() if k + "_skip" in e
    )
    if skip:
        skip = " " + skip
    if full:
        header = [
            "Proof",
            "$n$",
            "Witnesses",
            "Source (B)",
            "Integer text (B)",
            "Object (B)",
            "Build (s)",
            "Replay (s)",
            "Build / Replay peak RSS (MiB)",
        ]

        def detail(row):
            name = METHODS.get(row["module"], "Packed signed")
            if row["output"] != "dot":
                name += " · " + SYSTEMS[row["output"]]
            rss = (
                "—"
                if row["status"] != "ok"
                else " / ".join(
                    f"{row[stage + '_rss_KiB'] / 1024:.1f}" for stage in ("build", "replay")
                )
            )
            return [
                name,
                row["n"],
                row["scalar_witnesses"],
                row["source_B"],
                row["integer_text_B"],
                row.get("olean_B", "—"),
                *times(row),
                rss,
            ]

        return f"""# Dense product results

[Method and commands](../../docs/product-benchmarks.md) · [Raw data]({raw.name})

## Numerical products

Nine timed products after warmup. Each ratio divides the sum of widths by the corresponding Julia matrix product's sum.{skip}

{systems}

## One supplied dot-product enclosure per order

{table(header, [detail(rows[n, m]) for n in (2, 3, 4, 8) for m in METHODS if (n, m) in rows])}

## Supplied library outputs

{table(header, [detail(r) for r in data["proofs"] if r["output"] != "dot"])}

## Center–radius formula only

{formula_table(data)}

## Environment

```json
{json.dumps(e, indent=2)}
```
"""
    proofs = table(
        [
            "Proof for $n=8$",
            "Scalar witnesses",
            "Source (B)",
            "Integer text (B)",
            "Build (s)",
            "Replay (s)",
        ],
        [
            [
                METHODS[m],
                r["scalar_witnesses"],
                f"{r['source_B']:,}",
                f"{r['integer_text_B']:,}",
                *times(r),
            ]
            for m in ("Direct", "DotDense", "DotPacked")
            for r in [rows[8, m]]
        ],
    )
    norm = rows[8, "Norm"]
    norm_note = (
        f"The `norm_num` variant exceeded {norm['timeout_s']} s at this order."
        if norm["status"] == "timeout"
        else "The full table includes the `norm_num` variant."
    )
    supplies = " and ".join(name for k, name in SYSTEMS.items() if k in num[8])
    same = (
        " The kv output matches the scalar dot products bit for bit."
        if "kv" in num[8] and num[8]["kv"]["sha256"] == num[8]["dot"]["sha256"]
        else ""
    )
    large = " · ".join(
        f"**$n={n}$** ({n * n:,} intervals) " + " / ".join(times(rows[n, "IaPacked"])) + " s"
        for n in (64, 128)
    )
    formula = ""
    if data["formula"]:
        formula = (
            "\n\n**Center–radius formula only** (Build / Replay). "
            + " · ".join(
                f"**$n={r['n']}$** {float(r['lean_s']):.2f} / {float(r['replay_s']):.2f} s"
                for r in data["formula"]
            )
            + ". Lean proves $D-R\\le XY\\le D+R$ symbolically. At order 10,000 the formula covers 100 million positions without computing or checking 100 million supplied intervals."
        )
    cpp = f"{e['compiler']} · Boost {e['boost']}" if "kv" in e else "kv unavailable"
    return rf"""{TITLE}

For interval matrices $A,B\in\mathbb{{IR}}^{{n\times n}}$, numerical libraries compute $C\supseteq AB$. Intval2Lean certifies the supplied endpoints in Lean.

$$
\boxed{{\forall X\in A,\ \forall Y\in B,\quad XY\in C}}
$$

**Compute $C$** on identical binary64 inputs. Times are medians of nine products after warmup. kv uses a scalar triple loop. Width ratios compare sums of widths with Julia's `A * B`.{skip}

{systems}

**Same theorem, different proof terms.** At $n=8$, all three proofs use the same 64 supplied scalar dot-product intervals. Lean checked equality with one common statement. Moving from explicit to packed changed Build time from **{a["build_s"]:.2f} s to {b["build_s"]:.2f} s ({a["build_s"] / b["build_s"]:.2f}×)**. The Replay ratio was **{a["replay_s"] / b["replay_s"]:.2f}×**.

{proofs}

The direct proof bounds each scalar product from its four corners in Lean. Explicit certificates supply each scalar bound. Packing combines checks into integer operations. {norm_note}

Lean also certified the exact order-eight outputs of {supplies}.{same}

**Supplied Julia matrix product** (Build / Replay). {large}.{formula}

Build includes startup, imports, compilation and the axiom audit. Replay runs `leanchecker`. Each is one wall-time observation with dependencies prebuilt.

```text
{e["cpu"]} · {e["os"]} · {e["kernel"]} · {e["ram_KiB"] / 2**20:.1f} GiB
Julia {e["julia"]} · OpenBLASConsistentFPCSR {e["ia_blas"]} · 1 thread · 1 logical CPU · 1 worker
{cpp}
Lean {e["lean"].split()[2].rstrip(",")} · Mathlib {e["mathlib"][:12]} · LeanCert {e["LeanCert"][:12]} · Intval2Lean {e["intval2lean"][:12]}
```

[All sizes and versions]({raw.with_suffix(".md")}) · [Raw samples]({raw}) · [Runner](benchmark/product/run.py) · [Methods and reproduction](docs/product-benchmarks.md)
"""


def formula_table(data):
    return table(
        [
            "Order",
            "Modules",
            "Source (B)",
            "Input payload (B)",
            "Object (B)",
            "Build (s)",
            "Replay (s)",
        ],
        [
            [
                r["n"],
                r["modules"],
                r["source_B"],
                r["payload_B"],
                r["olean_B"],
                r["lean_s"],
                r["replay_s"],
            ]
            for r in data["formula"]
        ],
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("raw", type=Path)
    cli.add_argument(
        "--write", action="store_true", help="write the historical detailed tables beside the JSON"
    )
    args = cli.parse_args()
    data = json.loads(args.raw.read_text())
    excerpt = render(data, args.raw)
    if args.write:
        args.raw.with_suffix(".md").write_text(render(data, args.raw, True))
    else:
        print(excerpt, end="")
