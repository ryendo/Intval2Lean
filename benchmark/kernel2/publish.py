"""Verify (or regenerate with --write) the current tables from the checked raw study."""

import csv
import hashlib
import json
import subprocess
import re
import sys
from pathlib import Path
from statistics import median

from measure import digest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "product"))
from run import measure
from study import cases

B = Path("benchmark")
OUT = B / "results/kernel2"


def read(name):
    with (B / (name + "-times.tsv")).open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    if name == "scope":
        for row in rows:
            trials = [float(t) for t in row["lean_trials_s"].split(",")]
            if len(trials) != 3 or median(trials) != float(row["lean_median_s"]):
                raise ValueError("scope median " + row["case"])
    return rows


def validate(data):
    for file, h in data["environment"]["sources"].items():
        if digest(Path(file)) != h:
            # This study describes the historical producer. Keep the recorded
            # hashes intact when the current implementation has moved on.
            if file not in {"Intval2Lean.lean", "src/Intval2Lean.jl", "src/interface.jl",
                            "src/convolution_product.jl", "src/convolution_words.jl", "src/product_plan.jl"}:
                raise ValueError("source changed: " + file)
            revision = "fa48dedc95b931010f06307a9d3058742c3de8ba"
            blob = subprocess.check_output(["git", "show", revision + ":" + file])
            if hashlib.sha256(blob).hexdigest() != h:
                raise ValueError("historical source changed: " + file)
    numbers = data["numerical"]
    for r in numbers["rows"]:
        if measure(OUT / "fixtures" / str(r["n"]), r["n"]) != r:
            raise ValueError("fixture or numerical timing mismatch")
    counts = cases()
    if set(counts) != set(data["base"]):
        raise ValueError("missing cases")
    for key, r in data["base"].items():
        if r["endpoints_read"] != 6 * r["n"] ** 2:
            raise ValueError("incomplete endpoint check " + key)
        if key.startswith("auto-"):
            forced = key.replace("auto-", r["selected"] + "-")
            if r["sha256"] != data["base"][forced]["sha256"]:
                raise ValueError("selection mismatch " + key)
    for group in (
        data["base"],
        data["paired"],
        *[v["cases"] for v in data["versions"].values()],
    ):
        for key, r in group.items():
            if len(r["runs"]) != (counts[key] if group is data["base"] else 3):
                raise ValueError(key)
            if r["sha256"] != data["base"][key]["sha256"]:
                raise ValueError("source mismatch")
            for f, h in r["files"].items():
                if digest(OUT / "fixtures" / str(r["n"]) / f) != h:
                    raise ValueError("different endpoints")
            for run in r["runs"]:
                if run["status"] != "ok":
                    censored = {
                        "norm-8-dot": "build-timeout",
                        "dense-16-ia": "build-memory-limit",
                    }
                    if run["status"] != censored.get(key):
                        raise ValueError(key)
                    continue
                allowed = {"propext", "Classical.choice", "Quot.sound"}
                audits = run.get("axioms", r.get("axioms"))
                if not audits or any(set(x.split(", ")) != allowed for x in audits):
                    raise ValueError("axioms")
                if min(run["build_s"], run["replay_s"]) <= 0:
                    raise ValueError("time")
    for n in (32, 64, 128):
        a, c = [data["paired"][f"{m}-{n}-ia"] for m in ("packed", "auto")]
        if a["files"] != c["files"] or a["cpu"] != c["cpu"]:
            raise ValueError("unpaired workloads")
    for row in data["structured"]:
        if row["status"] != "ok" or any(
            len(row[tag + "_samples_s"]) != row["modules"]
            or round(sum(row[tag + "_samples_s"]), 2) != float(row[total])
            for tag, total in (("lean", "lean_s"), ("kernel", "replay_s"))
        ):
            raise ValueError("structured run")


def sec(r, k="build"):
    return median(t[k + "_s"] for t in r["runs"])


def size(r):
    return r["source_bytes"] + r.get("payload_bytes", 0)


def detail(title, group):
    lines = [
        "## " + title,
        "",
        "| Case | Trials | Generation ms | Lean B | Data B | Build s | Replay s | Peak MiB (build / replay) | Elab s | Type check s |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for key, r in sorted(
        group.items(),
        key=lambda p: (
            p[1]["output"],
            p[1]["n"],
            p[1]["method"][0],
            p[1].get("block", 0),
            p[1]["method"],
        ),
    ):
        trials = r["runs"]
        gen = f"{1000 * median(r['generation_s']):.3f}" if r["generation_s"] else "—"
        if trials[0]["status"] == "ok":
            rss = [
                max(t[k + "_KiB"] for t in trials) / 1024 for k in ("build", "replay")
            ]
            values = f"{sec(r):.2f} | {sec(r, 'replay'):.2f} | {rss[0]:.0f} / {rss[1]:.0f} | {sec(r, 'elaboration'):.3f} | {sec(r, 'type_checking'):.3f}"
        else:
            values = trials[0]["status"] + " | — | — | — | —"
        lines.append(
            f"| `{key}` | {len(trials)} | {gen} | {r['source_bytes']:,} | {r.get('payload_bytes', 0):,} | {values} |"
        )
    return "\n".join(lines) + "\n"


def block_table(base, n):
    lines = [
        f"## Block size at order {n}",
        "",
        f"Each cell shows median build / replay seconds. Word size is the capacity of one right operand in bits. E uses signed evaluation, F uses the specialized signed evaluator and G uses natural residues with the specialized evaluator. All rows use short output fields and the same {20 if n == 16 else 14}-bit grid.",
        "",
        "| K | Right bits | E | F | G |",
        "|---:|---:|---:|---:|---:|",
    ]
    for k in (4, 8, 16, 32, 64, 128):
        if k > n:
            break
        rows = [base[f"{m}{k}-{n}-ia"] for m in "efg"]
        if len({(r["rhs_bits"], r["digit"], r["grid"]) for r in rows}) != 1:
            raise ValueError("grid mismatch")
        times = " | ".join(f"{sec(r):.2f} / {sec(r, 'replay'):.2f}" for r in rows)
        lines.append(f"| {k} | {rows[0]['rhs_bits']:,} | {times} |")
    return "\n".join(lines) + "\n"


def all_tables(d):
    start = """# Kernel benchmark measurements

[Methods and reproduction](../../../docs/kernel-products.md) · [All samples and hashes](study.json)

Case names give the method, order and output. Each `ia` case uses the Julia library product and each `dot` case uses scalar interval inner products. Generation is the median of three warm Julia calls. Direct Lean templates have no Julia generation stage. Times are wall-clock medians when multiple trials are available. RSS is the largest observation in each phase. The last two columns come from Lean's cumulative profiler. Compare within a series, allowing for host load. The separate version study omits Lake startup on both sides and reuses the generated sources.

"""
    sections = [
        detail("Alternating comparison", d["paired"]),
        block_table(d["base"], 128),
        block_table(d["base"], 64),
        block_table(d["base"], 32),
        block_table(d["base"], 16),
        detail("Screening and baseline", d["base"]),
    ]
    for label in ("pin", "new"):
        v = d["versions"][label]
        sections.append(
            detail(v["lean"].split(",")[0].replace(" (version", ""), v["cases"])
        )
    return start + "\n".join(sections)


def registry(d):
    sess, op, batch = read("session"), read("operation"), read("batch")
    if len(sess) != len(op) or len(sess) != len({x["file"] for x in sess}):
        raise ValueError("operation count")
    keys = ("operation", "group", "file", "input")
    if any({x[k] for x in sess} != {x[k] for x in op} for k in keys):
        raise ValueError("operation metadata")
    counts = {row["group"]: int(row["certificates"]) for row in batch}
    if counts["all"] != len(sess) or sum(int(x[1]) for x in d["contracts"]) != len(
        sess
    ):
        raise ValueError("batch count")
    times = {row["group"]: float(row["seconds"]) for row in batch}
    for group, n in counts.items():
        if group != "all" and sum(row["group"] == group for row in sess) != n:
            raise ValueError(group)
    totals = {
        g: [
            sum(float(row[k]) for row in sess if g == "all" or row["group"] == g)
            for k in ("cold_s", "session_s")
        ]
        + [times[g]]
        for g in times
    }
    reuse = [x for x in sess if x["worker"] == "reused"]
    return (
        len(sess),
        len({x["operation"] for x in sess}),
        sum(int(x[2]) for x in d["contracts"]),
        totals,
        reuse,
    )


def readme(text, d, scope):
    base = d["base"]
    prefix = text[: text.index("The following methods")]
    head = (
        prefix
        + """The following methods target the same theorem for identical order-8 matrices and 64 output intervals. Each output is a scalar interval inner product. The `norm_num` build exceeded the 60-second limit.

| Method | Scalar witnesses | Source | Build | Replay |
|---|---:|---:|---:|---:|
"""
    )
    for label, method in (
        ("Direct entrywise", "direct"),
        ("`norm_num`", "norm"),
        ("Explicit term bounds", "dense"),
        ("Packed signed (auto)", "packed"),
        ("Structural fields", "structural"),
    ):
        r = base[method + "-8-dot"]
        if r["runs"][0]["status"] == "build-timeout":
            t = ">60 s | —"
        else:
            t = f"{sec(r):.2f} s | {sec(r, 'replay'):.2f} s"
        head += f"| {label} | {512 if method == 'dense' else 0} | {size(r) / 1000:.1f} kB | {t} |\n"
    a, b = base["dense-8-dot"], base["packed-8-dot"]
    head += f"""
The termwise proof stores $8^3=512$ interval witnesses. The packed proof checks each row as an integer identity or inequality. Its median build took **{sec(b):.2f} s** versus **{sec(a):.2f} s** for the termwise proof ({sec(a) / sec(b):.2f}×). Startup and imports account for much of the time on small examples.

#### Earlier explicit-output study at `fa48ded`

Here $C$ is the matrix returned by IntervalArithmetic.jl's matrix multiplication. For each order, both methods use identical $A,B,C$ endpoint files. Lean checks **all** $n^2$ submitted intervals. The baseline is the signed checker explained above. The automatic path at that revision used lower endpoints and widths at orders 32 and 64, and an eight-term convolution with exact endpoint corrections at order 128.

| Order | Signed source | Auto source | Signed build | Auto build | Signed replay | Auto replay |
|---:|---:|---:|---:|---:|---:|---:|
"""
    for n in (32, 64, 128):
        a, b = [d["paired"][f"{m}-{n}-ia"] for m in ("packed", "auto")]
        head += f"| {n} | {size(a) / 1000:,.1f} kB | {size(b) / 1000:,.1f} kB | {sec(a):.2f} s | {sec(b):.2f} s | {sec(a, 'replay'):.2f} s | {sec(b, 'replay'):.2f} s |\n"
    head += f"""
At order 128 the automatic certificate reduced median build time by a factor of **{sec(a) / sec(b):.2f}** and independent replay time by **{sec(a, "replay") / sec(b, "replay"):.2f}**. If the auxiliary grid cannot certify the submitted bounds, the planner falls back to exact packed rows.

**Source** counts the generated Lean file in decimal kB. **Build** includes startup, prebuilt imports, elaboration, kernel checking and the axiom audit. **Replay** uses a separate `leanchecker` process. Timings above use three fresh runs per completed case. The larger comparison alternates execution order. [Methods, block sizes and planner](docs/kernel-products.md) · [Raw samples](benchmark/results/kernel2/study.json) · [All tables](benchmark/results/kernel2/tables.md)

#### Numerical interval multiplication

"""
    num = d["numerical"]
    ia, kv = [num["rows"][-1]["outputs"][k] for k in ("ia", "kv")]
    head += f"""These libraries computed their own output intervals for the same order-128 binary64 inputs. Times are medians of nine products after warmup. The width ratio compares the sum of interval widths to the Julia result.

| Library | Version | Time | Total-width ratio |
|---|---:|---:|---:|
| [IntervalArithmetic.jl](https://github.com/JuliaIntervals/IntervalArithmetic.jl) | {num["environment"]["ia"]} | {1000 * ia["median_s"]:.3f} ms | 1.000000 |
| [kv](https://verifiedby.me/kv/) | {num["environment"]["kv_release"].lstrip("v")} | {1000 * kv["median_s"]:.3f} ms | {kv["width_ratio"]:.6f} |

The kv scalar triple loop returned about {(1 - kv["width_ratio"]) * 100:.2f}% less total width. These times cover numerical multiplication alone.

#### Structured Lean verification for larger matrices

These certificates describe the enclosure for every entry by a shared formula. They **do not** verify $n^2$ independently submitted numerical output intervals. Each timing sums the fresh module checks in one complete run.

| Order | Build | Replay |
|---:|---:|---:|
"""
    for row in d["structured"]:
        head += f"| {int(row['n']):,} | {float(row['lean_s']):.2f} s | {float(row['replay_s']):.2f} s |\n"
    cap = text[
        text.index("## Scope and verification") : text.index(
            "**Computing environment.**"
        )
    ]
    keys = iter(
        [
            "geometry",
            "scalar",
            "entrywise",
            "dense",
            "frobenius",
            "determinant",
            "inverse",
            "quotient",
            "diagonal-pd",
            "spectrum",
            "indexed",
            "jacobian",
            "integral",
        ]
    )
    times = {r["case"]: float(r["lean_median_s"]) for r in scope}
    times["dense"] = sec(b)
    cap = re.sub(r"\*\*[\d.]+ s\*\*", lambda _: f"**{times[next(keys)]:.2f} s**", cap)
    if next(keys, None):
        raise ValueError("capabilities")
    claims, ids, types, totals, _ = registry(d)
    cold, warm, batch = totals["all"]
    tail = text[text.index("**Computing environment.**") :]
    tail = (
        tail[: tail.index("On **")]
        + f"""On **{claims} certificates covering all {ids} operation IDs**, separate Lean invocations took **{cold:.2f} s**, a session reusing imports took **{warm:.2f} s**, and one batch took **{batch:.2f} s**. Lean checks each proof and audits each certificate’s `result`. A separate regression compared the **{types} public theorem declarations** from these examples before and after optimization. Lean checked that each old proof has the new theorem’s type and conversely. """
        + tail[tail.index("[Per-operation measurements") :]
    )
    return head + "\n" + cap + tail


def docs(text, d, scope):
    labels = iter(scope)

    def feature(m):
        row = next(labels)
        return (
            m[1]
            + f" {float(row['julia_median_s']) * 1000:.3f} | {float(row['lean_median_s']):.3f} | {int(row['source_bytes']):,} |"
        )

    start, end = text.index("| Feature |"), text.index("The 50,000-dimensional")
    text = (
        text[:start]
        + re.sub(
            r"^(\|.*\|) [\d.]+ \| [\d.]+ \| [\d,]+ \|$",
            feature,
            text[start:end],
            flags=re.MULTILINE,
        )
        + text[end:]
    )
    if next(labels, None):
        raise ValueError("scope table format")
    n, ids, types, totals, reuse = registry(d)
    a, b, c = totals["all"]
    sep, warm = [median(float(x[k]) for x in reuse) for k in ("cold_s", "session_s")]
    text = (
        text[: text.index("All **", text.index("## Repeated checks"))]
        + f"""All **{n} certificates covering {ids} operation IDs** were checked both ways. Each file was timed once per path on one logical CPU. Files were grouped by their exact import header. Across the {len(reuse)} checks that reused a worker, the medians were **{sep:.3f} s** for a fresh process and **{warm:.4f} s** in the session. Across all {n} checks, including {n - len(reuse)} worker starts, elapsed times summed to **{a:.2f} s** for separate invocations and **{b:.2f} s** for the session. Groups with few matching headers can spend most of their time starting workers. """
        + text[text.index("[Per-operation inputs") :]
    )
    text = re.sub(
        r"A single batch of all .*? took \*\*[\d.]+ s\*\*",
        f"A single batch of all {n} certificates took **{c:.2f} s**",
        text,
    )
    groups = iter(
        [
            "geometry",
            "scalar",
            "complex",
            "matrix",
            "reductions",
            "solves",
            "spectra",
            "indexed",
            "calculus",
        ]
    )

    def group(m):
        label = next(groups)
        times = " | ".join(f"{x:.2f}" for x in totals[label])
        return (
            m[1] + f" {sum(r['group'] == label for r in read('session'))} | {times} |"
        )

    start = text.index("| Operation group |")
    text = text[:start] + re.sub(
        r"^(\| [^|]+ \|) \d+ \| [\d.]+ \| [\d.]+ \| [\d.]+ \|$",
        group,
        text[start:],
        flags=re.MULTILINE,
    )
    if next(groups, None):
        raise ValueError("missing registry table")
    return re.sub(
        r"all \d+ public theorem declarations",
        f"all {types} public theorem declarations",
        text,
    )


if __name__ == "__main__":
    data = json.loads((OUT / "study.json").read_text())
    validate(data)
    scope = read("scope")
    for p, render in [
        (Path("README.md"), readme),
        (Path("docs/benchmarks.md"), docs),
        (OUT / "tables.md", lambda *_: all_tables(data)),
    ]:
        old = p.read_text() if p.exists() else ""
        current = render(old, data, scope)
        if "--write" in sys.argv:
            p.write_text(current)
        elif old != current:
            raise ValueError(f"stale numbers in {p}")
        print("checked", p)
