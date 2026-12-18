"""Collect phase measurements, validate claim bindings and render the data tables."""

import argparse
import json
import math
import platform
import subprocess
import tomllib
from pathlib import Path
from statistics import mean, median

from decode import digest, require
from study import BASE, HERE, ORDERS, N, params

PUBLISHED = HERE.parent / "results/kernel4"
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
CONDITIONS = {
    "mixed": "cover",
    "unit": "convolution",
    "sharp": "convolution",
    "wide": "cover",
    "point": "cover",
    "generic": "convolution",
    "groups": "cover",
    "crossing": "structural",
}


def read(p):
    return json.loads(p.read_text())


def read_case(d):
    src = d / "Case.lean"
    rec = {
        "bytes": src.stat().st_size,
        "source": digest(src),
        "runs": [read(x) for x in sorted(d.glob("run*.json"))],
    }
    if (d / "generation.toml").exists():
        rec["producer"] = tomllib.loads((d / "generation.toml").read_text())
    if (d / "decode.json").exists():
        rec["decode"] = read(d / "decode.json")
    return rec


def cases(max_order):
    return [
        f"{m}-{n}" for m, orders in ORDERS.items() for n in orders if n <= max_order
    ]


def collect(root, max_order):
    def version(cmd):
        return subprocess.check_output([cmd, "--version"], text=True).strip()

    hardware = next(
        (
            x.split(":", 1)[1].strip()
            for x in Path("/proc/cpuinfo").read_text().splitlines()
            if x.startswith("model name")
        ),
        platform.machine(),
    )
    return {
        "baseline": BASE,
        "max_order": max_order,
        "cpu": hardware,
        "lean": version("lean"),
        "julia": version("julia"),
        "python": platform.python_version(),
        "platform": platform.platform(),
        "cases": {name: read_case(root / "study" / name) for name in cases(max_order)},
        "conditions": {
            name: read_case(root / "conditions" / name) for name in CONDITIONS
        },
        "imports": {
            name: read_case(root / "imports" / name) for name in ("k8", "thin", "zip")
        },
    }


def finished(run):
    return run["build"]["status"] == "ok" and run["replay"]["status"] == "ok"


def validate(data):
    require(
        data["baseline"] == BASE
        and set(data["cases"]) == set(cases(data["max_order"])),
        "series",
    )
    require(
        set(data["conditions"]) == set(CONDITIONS)
        and set(data["imports"]) == {"thin", "zip", "k8"},
        "controls",
    )
    inputs = {}
    for group in ("cases", "conditions", "imports"):
        for name, rec in data[group].items():
            if group == "cases":
                method, size = name.split("-")
                n = int(size)
                count, limit, mem = params(name)
                g = rec["producer"]
                d = rec["decode"]
                k = (
                    int(method[1:])
                    if method.startswith("k")
                    else 8
                    if method == "row8"
                    else n
                )
                p = n if method.startswith("k") or method == "row8" else 1
                w = d["stride"]
                require(
                    g["status"] == "ok"
                    and len(g["generation_s"]) == len(g["save_s"]) == 3,
                    name,
                )
                require(
                    min(g["generation_s"]) > 0
                    and min(g["save_s"]) > 0
                    and g["producer_peak_KiB"] > 0,
                    name,
                )
                require(
                    set(g["inputs"]) == set("ABC")
                    and inputs.setdefault(n, g["inputs"]) == g["inputs"] == d["inputs"],
                    name,
                )
                require(
                    d["endpoints"] == 6 * n * n and d["source"] == rec["source"], name
                )
                require(
                    (
                        d["block"],
                        d["inner_blocks"],
                        d["prototypes"],
                        d["rhs_bits"],
                        d["long_bits"],
                        d["block_products"],
                    )
                    == (k, n // k, p, w * k * p, w * (k + k * p - 1), 4 * n * (n // k)),
                    name,
                )
            elif group == "conditions":
                count, limit, mem = 1, 100, 3550
                require(rec["producer"]["mode"] == CONDITIONS[name], name)
            else:
                count, limit, mem = 2, 72, 3550
            require(len(rec["runs"]) == count, name)
            for t, r in enumerate(rec["runs"], 1):
                require(
                    len(r["cpu"]) >= 1
                    and min(r["cpu"]) >= 0
                    and r["trial"] == t
                    and r["MiB"] == mem
                    and r["seconds"] == limit,
                    name,
                )
                require(
                    r["source"] == rec["source"] and r["source_B"] == rec["bytes"] > 0,
                    name,
                )
                for stage in ("build", "replay"):
                    v = r[stage]
                    require(v["wall_s"] > 0 and v["peak_KiB"] > 0, name)
                    if v["status"] != "ok":
                        require(
                            (v["status"] == "timeout" and v["wall_s"] >= limit)
                            or (v["status"] == "rss" and v["peak_KiB"] >= mem * 1024),
                            name,
                        )
                        require(
                            group == "cases" and v["status"] in ("rss", "timeout"), name
                        )
                        break
                    if stage == "build" and group != "imports":
                        require(
                            r["claims"] == ["Study"]
                            and r["axioms"] == AXIOMS
                            and r["olean_B"] > 0,
                            name,
                        )
                        require(
                            all(
                                r["profile_s"][s] > 0
                                for s in (
                                    "type checking",
                                    "parsing",
                                    "elaboration",
                                    "import",
                                )
                            ),
                            name,
                        )


def measurements(rec):
    runs = rec["runs"]
    if not all(map(finished, runs)):
        return {}
    values = {
        k: [r["profile_s"].get(k, 0) for r in runs]
        for k in [
            "type checking",
            "elaboration",
            "parsing",
            "import",
            "interpretation",
            ".olean serialization",
        ]
    }
    for stage in ["build", "replay"]:
        values[stage] = [r[stage]["wall_s"] for r in runs]
    return values


def slope(points):
    x = [math.log(n) for n, _ in points]
    y = [math.log(t) for _, t in points]
    mx, my = mean(x), mean(y)
    return sum((a - mx) * (b - my) for a, b in zip(x, y)) / sum(
        (a - mx) ** 2 for a in x
    )


def render(data):
    validate(data)
    cases = data["cases"]

    def stat(xs):
        return (
            f"{median(xs):.4g}"
            if len(xs) == 1
            else f"{median(xs):.4g} [{min(xs):.4g}, {max(xs):.4g}]"
        )

    lines = [
        "# Measured column covers",
        "",
        f"{data['cpu']}, {data['lean'].split(',')[0].replace('(version ', '')}, {data['julia'].replace('julia version ', 'Julia ')}.",
        "Times in seconds show the median and observed range. Warm Julia has three trials. Each timed proof has two attempts. RSS is the largest observed KiB divided by 1024. Every completed case certifies all submitted intervals. See [protocol and limits](../../../docs/column-covers.md).",
        "",
        "## Phase timings",
        "",
        "| Method and order | Warm Julia | Type checking | Fresh build | Replay | Peak MiB build / replay | Source bytes |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for name, rec in cases.items():
        times = measurements(rec)
        peak = " / ".join(
            str(
                round(
                    max(r[stage]["peak_KiB"] for r in rec["runs"] if stage in r) / 1024
                )
            )
            if any(stage in r for r in rec["runs"])
            else "—"
            for stage in ["build", "replay"]
        )
        msg = ", ".join(
            r["build"]["status"]
            if r["build"]["status"] != "ok"
            else r["replay"]["status"]
            for r in rec["runs"]
        )
        vals = (
            " | ".join(stat(times[k]) for k in ("type checking", "build", "replay"))
            if times
            else f"— | {msg} | —"
        )
        lines.append(
            f"| {name} | {stat(rec['producer']['generation_s'])} | {vals} | {peak} | {rec['bytes']:,} |"
        )
    lines += [
        "",
        "## Breakdown and bit lengths",
        "",
        "Median profiler seconds. Counters may overlap. Products count the four selected convolutions per row and block. The final column bounds the length of an unfolded convolution in bits before sign and guard adjustments.",
        "",
        "| Case | Import | Parse | Elab | Interpretation | Save .olean | Field bits | Products | Right bits | Long bits |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for name, rec in cases.items():
        t = measurements(rec)
        d = rec["decode"]
        vals = " | ".join(
            f"{median(t[k]):.4g}" if t else "—"
            for k in (
                "import",
                "parsing",
                "elaboration",
                "interpretation",
                ".olean serialization",
            )
        )
        lines.append(
            f"| {name} | {vals} | {d['stride']} | {d['block_products']:,} | {d['rhs_bits']:,} | {d['long_bits']:,} |"
        )
    lines += [
        "",
        "## Import controls",
        "",
        "| Imports | Build | Replay |",
        "|---|---:|---:|",
    ]
    for name, rec in data["imports"].items():
        t = measurements(rec)
        lines.append(f"| {name} | {stat(t['build'])} | {stat(t['replay'])} |")
    lines += [
        "",
        "## Measured ratios",
        "",
        "Each column uses the fastest completed baseline median for that measure among the tested block lengths at the same order. Values above one favour the column cover. The order-2048 comparison uses the same extended limits for k16 and thin.",
        "",
        "| Order | Type checking | Build | Replay |",
        "|---|---:|---:|---:|",
    ]
    for n in N:
        if f"thin-{n}" not in cases:
            continue
        t = measurements(cases[f"thin-{n}"])
        if not t:
            continue
        choices = {
            k: measurements(cases[f"k{k}-{n}"])
            for k in (8, 16, 32)
            if f"k{k}-{n}" in cases
        }
        ratios = []
        for key in ("type checking", "build", "replay"):
            opts = [(median(v[key]), k) for k, v in choices.items() if v]
            if opts:
                best, k = min(opts)
                ratios.append(f"{best / median(t[key]):.2f}× (k{k})")
            else:
                ratios.append("—")
        lines.append(f"| {n} | " + " | ".join(ratios) + " |")
    lines += [
        "",
        "## Log-log fits",
        "",
        "Least squares on completed medians from order 128 onwards. Wall times include startup. Each fit describes this sample only.",
        "",
        "| Method | Orders | Type checking | Build | Replay |",
        "|---|---|---:|---:|---:|",
    ]
    for method, orders in ORDERS.items():
        ts = {
            n: measurements(cases[f"{method}-{n}"])
            for n in orders
            if n >= 128 and f"{method}-{n}" in cases
        }
        ns = [n for n, t in ts.items() if t and len(t["build"]) >= 2]
        if len(ns) < 3:
            continue
        slopes = [
            slope([(n, median(ts[n][k])) for n in ns])
            for k in ("type checking", "build", "replay")
        ]
        lines.append(
            f"| {method} | "
            + ", ".join(map(str, ns))
            + " | "
            + " | ".join(f"{v:.3f}" for v in slopes)
            + " |"
        )
    lines += [
        "",
        "## Order-eight controls with explicit endpoint equalities",
        "",
        "| Input | Accepted by | Build | Replay |",
        "|---|---|---:|---:|",
    ]
    for name, rec in data["conditions"].items():
        t = measurements(rec)
        lines.append(
            f"| {name} | {rec['producer']['mode']} | {stat(t['build'])} | {stat(t['replay'])} |"
        )
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path, nargs="?")
    parser.add_argument("--max-order", type=int, default=4096)
    a = parser.parse_args()
    if a.root:
        raw = collect(a.root, a.max_order)
        tables = render(raw)
        (a.root / "study.json").write_text(json.dumps(raw, indent=2) + "\n")
        (a.root / "tables.md").write_text(tables)
    else:
        require(
            render(read(PUBLISHED / "study.json"))
            == (PUBLISHED / "tables.md").read_text(),
            "stale tables",
        )
