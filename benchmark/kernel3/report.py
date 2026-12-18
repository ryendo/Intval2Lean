"""Collect the explicit-output study. The archived tables can also be checked offline."""

import argparse
import hashlib
import json
import platform
import re
import subprocess
import tomllib
from pathlib import Path
from statistics import median

from audit import digest, inputs, require
from batch import LABELS, NAMES
from study import BASE, FORCED, GROUPS, HERE, SMALL, specs

PUBLISHED = HERE.parent / "results/kernel3"
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
COUNTS = ["old-128-ia", "signedk8b14r32-128-ia", "residuek8b14r32-128-ia", FORCED[128]]


def read(path):
    return json.loads(path.read_text())


def sources():
    files = [
        Path(x)
        for x in (
            "lean-toolchain",
            "lake-manifest.json",
            "Intval2Lean.lean",
            "benchmark/product/inputs.jl",
            "benchmark/product/direct.lean.in",
            "benchmark/product/proofs.py",
            "benchmark/kernel2/readback.py",
        )
    ]
    for path, suffix in (
        ("Intval2Lean", "lean"),
        ("src", "jl"),
        ("benchmark/kernel3", "*"),
    ):
        files.extend(
            x
            for x in Path(path).rglob("*." + suffix)
            if x.suffix in {".lean", ".jl", ".py"}
        )
    return {str(f): digest(f) for f in sorted(files)}


def collect(root):
    data = {
        "baseline": BASE,
        "sources": sources(),
        "cases": {},
        "groups": {},
        "expr": {},
    }
    data["literals"] = read(root / "literals.json")
    data["batch"] = read(root / "batch/runs.json")
    require(
        all(
            r["batch"]["source"] == digest(root / "batch/batch/Case.lean")
            for r in data["batch"]
        ),
        "changed batch",
    )
    data["environment"] = dict(
        lean=subprocess.check_output(["lean", "--version"], text=True).strip(),
        mathlib=next(
            p["rev"]
            for p in read(Path("lake-manifest.json"))["packages"]
            if p["name"] == "mathlib"
        ),
        cpu=re.search(r"model name\s*:\s*(.*)", Path("/proc/cpuinfo").read_text())[1],
        memory_KiB=int(
            re.search(r"MemTotal:\s*(\d+)", Path("/proc/meminfo").read_text())[1]
        ),
        system=platform.system() + " " + platform.release(),
        python=platform.python_version(),
        lean_threads=1,
        **tomllib.loads((root / "data/julia.toml").read_text()),
    )
    for name in specs():
        d = root / "study" / name
        _, n, key = name.split("-")
        case = read(d / "read.json")
        case["generation"] = tomllib.loads((d / "generation.toml").read_text())
        for f, h in case["inputs"].items():
            require(h == digest(inputs(root, int(n), key) / f), name)
        if "source" in case:
            source = d / "Case.lean"
            require(case["source"] == digest(source), name)
            case["source_B"] = source.stat().st_size
            # Include the operand width of the previous packed implementations too.
            with source.open() as f:
                head = f.read(1048576)
            config = re.search(r"def cfg : Config \d+ \d+ := ⟨(\d+)", head)
            if config:
                case["comparison_stride"] = int(config[1]) + 1
            if "ConvolutionKernel" in head:
                k = int(re.search(r"Constants \d+ (\d+) ", head)[1])
                w = case["comparison_stride"] // k
                case.update(
                    block=k,
                    stride=w,
                    rhs_bits=int(n) * k * w,
                    long_bits=w * (k + int(n) * k - 1),
                    block_products_upper=4 * int(n) ** 2 // k,
                )
        if (d / "phases.toml").exists():
            case["phases"] = tomllib.loads((d / "phases.toml").read_text())
        data["cases"][name] = case
    for group, (path, count, _, _, names) in GROUPS.items():
        out = data["groups"][group] = {}
        for name in names:
            d = root / path / "study" / name
            runs = [read(p) for p in sorted(d.glob("run*.json"))]
            if (
                name.startswith("zero")
                and len(runs) == count + 1
                and runs[0]["build"]["status"] == "exit1"
            ):
                # Preserve the initial noncomputable-definition failure separately.
                data.setdefault("development", {})[name] = runs.pop(0)
            out[name] = runs
            if name.startswith("imports"):
                actual = digest(d / "Case.lean")
                require(all(r["source"] == actual for r in runs), name)
    for name in COUNTS:
        raw = (root / f"nodes-{name}.log").read_text()
        data["expr"][name] = {k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", raw)}
    for file in sorted((root / "early/study").glob("*/run*.json")):
        data.setdefault("development", {})["prototype-" + file.parent.name] = read(file)
    return data


def source_match(record):
    current = sources()
    if record == current:
        return True
    # The published series predates the column-cover implementation. Keep its
    # entire original manifest pinned when checking historical measurements.
    rev = "e70c2a90704582f6a6b4efeccaf48bb64d5688bb"
    if set(current) - set(record) != {
        "Intval2Lean/Alphabet.lean",
        "Intval2Lean/ColumnCover.lean",
        "Intval2Lean/ColumnMargin.lean",
        "Intval2Lean/ColumnDelta.lean",
        "Intval2Lean/MomentProjection.lean",
        "Intval2Lean/RowWords.lean",
        "Intval2Lean/SignProduct.lean",
        "Intval2Lean/SignSquare.lean",
        "Intval2Lean/SignTranscript.lean",
        "src/column_cover.jl",
    } or set(record) - set(current):
        return False
    for path in (
        "Intval2Lean.lean",
        "Intval2Lean/HexWord.lean",
        "src/Intval2Lean.jl",
        "src/interface.jl",
        "src/convolution_product.jl",
        "src/convolution_words.jl",
        "src/fused.jl",
        "benchmark/kernel3/report.py",
    ):
        blob = subprocess.check_output(["git", "show", rev + ":" + path])
        current[path] = hashlib.sha256(blob).hexdigest()
    return all(current[k] == v for k, v in record.items())


def validate(data):
    require(
        data["baseline"] == BASE and source_match(data["sources"]),
        "baseline or source drift",
    )
    cases = data["cases"]
    require(
        set(cases) == set(specs()) and set(data["groups"]) == set(GROUPS),
        "missing study",
    )
    for n in FORCED:
        result = data["literals"][str(n)]
        require(
            result["source"] == cases[f"new-{n}-ia"]["source"]
            and result["gaps"] == 3
            and result["words"] >= 4 * n + 2 * (n // 8),
            f"literal check {n}",
        )
    require(len(data["batch"]) == 3, "missing batch trial")
    cores = set()
    for trial, record in enumerate(data["batch"], 1):
        require(set(record) == {*NAMES, "batch"}, "batch coverage")
        for name, r in record.items():
            require(r["claims"] == (LABELS if name == "batch" else ["Study"]), name)
            require(r["trial"] == trial and r["axioms"] == AXIOMS, name)
            require(
                r["seconds"] == 90 and r["MiB"] == 3456 and len(r["cpu"]) == 1, name
            )
            cores.add(r["cpu"][0])
            require(
                all(
                    r[stage]["status"] == "ok"
                    and r[stage]["wall_s"] > 0
                    and r[stage]["peak_KiB"] > 0
                    for stage in ("build", "replay")
                ),
                name,
            )
            expected = data["batch"][0][name] if name == "batch" else cases[name]
            require(r["source"] == expected["source"], name)
    require(len(cores) == 1, "batch affinity")
    frozen = {}
    for name, case in cases.items():
        _, n, key = name.split("-")
        files = case["inputs"]
        require(
            set(files) == {"A", "B", key}
            and files == frozen.setdefault((n, key), files),
            name,
        )
        if key == "ia" and int(n) in SMALL:
            require(
                all(
                    digest(PUBLISHED.parent / "kernel2/fixtures" / n / f) == h
                    for f, h in files.items()
                ),
                name,
            )
        g = case["generation"]
        if g["status"] == "ineligible":
            require(g.get("reason") and "source" not in case, name)
            continue
        require(g["status"] == "ok" and case["endpoints"] == 6 * int(n) ** 2, name)
        for col in ("generation_s", "save_s"):
            require(len(g[col]) == 3 and min(g[col]) > 0, name)
        if "phases" in case:
            p = case["phases"]
            require(p["source"] == case["source"] and len(p["samples"]) == 3, name)
        if "block" in case:
            require(
                int(n) % case["block"] == 0
                and case["rhs_bits"] == int(n) * case["block"] * case["stride"],
                name,
            )
    for n, m in {8: "old-8-ia", 16: "old-16-ia", **FORCED}.items():
        require(cases[m]["source"] == cases[f"new-{n}-ia"]["source"], m)
    require(
        cases["direct-128-ia"]["source"] == cases["old-128-ia"]["source"],
        "convolution baseline",
    )
    for group, (_, count, timeout, cap, names) in GROUPS.items():
        batch = data["groups"][group]
        require(set(names) == set(batch), group)
        cpus = set()
        for name, runs in batch.items():
            require(
                len(runs) == count and len({r["trial"] for r in runs}) == count, name
            )
            for r in runs:
                require(len(r["cpu"]) == 1 and r["cpu"][0] >= 0, name)
                cpus.add(r["cpu"][0])
                require(r["seconds"] == timeout and r["MiB"] == cap, name)
                ctrl = name.startswith("imports")
                if not ctrl:
                    require(
                        all(cases[name][k] == r[k] for k in ("source", "source_B")),
                        name,
                    )
                for stage in ("build", "replay"):
                    s = r[stage]
                    require(
                        s["wall_s"] > 0 and s["peak_KiB"] > 0 and s["cpu_s"] > 0, name
                    )
                    if s["status"] != "ok":
                        require(s["status"] in ("timeout", "rss"), name)
                        require(
                            s["wall_s"] >= timeout
                            if s["status"] == "timeout"
                            else s["peak_KiB"] >= cap * 1024,
                            name,
                        )
                        require(stage == "replay" or "replay" not in r, name)
                        break
                    if stage == "build" and not ctrl:
                        require(
                            r["axioms"] == AXIOMS
                            and r["olean_B"] > 0
                            and r["profile_s"]["type checking"] > 0,
                            name,
                        )
        require(len(cpus) == 1, group)
    for name in COUNTS:
        x = data["expr"][name]
        require(
            0 < x["finalBody"] <= x["thmBodies"] <= x["all"]
            and 0 < x["theorems"] <= x["decls"],
            name,
        )


def compare_preparation(root, data):
    """Compare a freshly prepared study with a particular published report."""
    for name, case in data["cases"].items():
        _, size, key = name.split("-")
        d = root / "study" / name
        actual = read(d / "read.json")
        require(actual["inputs"] == case["inputs"], name)
        for tag, h in actual["inputs"].items():
            require(digest(inputs(root, int(size), key) / tag) == h, name)
        status = tomllib.loads((d / "generation.toml").read_text())["status"]
        require(status == case["generation"]["status"], name)
        src = d / "Case.lean"
        if status == "ok":
            require(actual["source"] == case["source"] == digest(src), name)
            require(actual["endpoints"] == case["endpoints"], name)
        else:
            require(not src.exists(), name)
    print(f"Matched {len(data['cases'])} prepared cases")


def spread(xs, digits=3):
    if not xs:
        return "—"
    return f"{median(xs):.{digits}f} [{min(xs):.{digits}f}, {max(xs):.{digits}f}]"


def render(data):
    cases = data["cases"]
    batches = data["groups"]
    lines = [
        "# Explicit numerical interval products",
        "",
        "[Methods and reproduction](../../../docs/fused-products.md) · [Individual observations](study.json)",
        "",
        (
            "Each cell gives the median [minimum, maximum]. Times are in seconds unless marked. "
            "Peak RSS includes imports. The raw file has CPU times, allocation counts, every Lean profiler counter, "
            "source and input hashes, and discarded prototype runs. Each group uses one logical CPU. "
            "A timeout contributes only the observed resource use until termination. No missing proof gets a speedup."
        ),
        "",
    ]

    def header(name, columns):
        lines.extend(
            [
                "## " + name,
                "",
                "| " + " | ".join(columns) + " |",
                "|---|" + "---:|" * (len(columns) - 1),
            ]
        )

    def row(*fields):
        lines.append("| " + " | ".join(map(str, fields)) + " |")

    def metric(rows, stage, key, divisor=1):
        return [r[stage][key] / divisor for r in rows if key in r.get(stage, {})]

    def normal(rows):
        return all(r.get("replay", {}).get("status") == "ok" for r in rows)

    header(
        "Paired speedups",
        [
            "Group",
            "Before",
            "After",
            "Build",
            "Type checking",
            "Replay",
            "Build RSS ratio",
            "Replay RSS ratio",
        ],
    )
    pairs = [("main", f"old-{n}-ia", f"new-{n}-ia") for n in (32, 64, 128)]
    pairs.extend(
        [
            ("forced256", "direct-256-ia", FORCED[256]),
            ("paired512", FORCED[512], "balancedk16b14r16-512-ia"),
            ("arithmetic", "direct-128-ia", FORCED[128]),
            ("arithmetic", "balancedSignedk8b14r32-128-ia", FORCED[128]),
            ("explicit", "dense-8-wide", "adaptive-8-wide"),
            ("conditions", "literal-8-wide", "adaptive-8-wide"),
            ("conditions", "old-8-wide", "adaptive-8-wide"),
            ("conditions", "old-16-cross", "adaptive-16-cross"),
            ("conditions", "old-16-narrow", "adaptive-16-narrow"),
        ]
    )
    pairs.extend(
        ("conditions", f"balancedk8b4r32-{n}-point", f"zerok8b4r32-{n}-point")
        for n in (32, 128)
    )
    for group, a, b in pairs:
        x, y = batches[group][a], batches[group][b]
        require(cases[a]["inputs"] == cases[b]["inputs"], a)
        if normal(x) and normal(y):
            row(
                group,
                a,
                b,
                *[
                    f"{median(metric(x, stage, key)) / median(metric(y, stage, key)):.2f}×"
                    for stage, key in [
                        ("build", "wall_s"),
                        ("profile_s", "type checking"),
                        ("replay", "wall_s"),
                        ("build", "peak_KiB"),
                        ("replay", "peak_KiB"),
                    ]
                ],
            )
    lines.extend(
        [
            "",
            "Ratios divide before by after, including memory. The order-8 and order-16 auto sources are unchanged.",
            "",
        ]
    )
    header("Import-adjusted estimates", ["Case", "Empty control", "Build", "Replay"])
    for name, runs in batches["main"].items():
        if name.startswith("imports") or not normal(runs):
            continue
        n = int(name.split("-")[1])
        control = (
            "old-8-ia"
            if n < 32
            else "new-128-ia"
            if name.startswith("new")
            else "old-32-ia"
            if n < 128
            else "old-128-ia"
        )
        ctrl = batches["main"]["imports" + control]
        if normal(ctrl):
            row(
                name,
                control,
                *[
                    f"{median(metric(runs, s, 'wall_s')) - median(metric(ctrl, s, 'wall_s')):.3f}"
                    for s in ("build", "replay")
                ],
            )
    lines.extend(
        [
            "",
            "These estimates subtract the median time of the matching import-only file. They include other frontend and file overhead.",
            "",
        ]
    )
    header(
        "Three independent products",
        [
            "Mode",
            "Build",
            "Type checking",
            "Replay",
            "Build MiB",
            "Replay MiB",
            "Source B",
            "Object B",
        ],
    )
    for label, names in [("Separate", NAMES), ("One module", ["batch"])]:

        def totals(stage, key, names=names):
            return [
                sum(trial[name][stage][key] for name in names)
                for trial in data["batch"]
            ]

        def peak(stage, names=names):
            return [
                max(trial[name][stage]["peak_KiB"] for name in names) / 1024
                for trial in data["batch"]
            ]

        row(
            label,
            spread(totals("build", "wall_s")),
            spread(totals("profile_s", "type checking")),
            spread(totals("replay", "wall_s")),
            spread(peak("build"), 0),
            spread(peak("replay"), 0),
            *[
                sum(data["batch"][0][name][k] for name in names)
                for k in ("source_B", "olean_B")
            ],
        )
    lines.extend(
        [
            "",
            "Each observation covers orders 32, 64 and 128. The separate measurements sum times and take maximum RSS within each round.",
            "",
        ]
    )
    for group, items in batches.items():
        _, reps, seconds, cap, _ = GROUPS[group]
        header(
            f"{group} ({reps} runs, {seconds} s, {cap} MiB per stage)",
            [
                "Case",
                "Build",
                "Type checking",
                "Replay",
                "Build MiB",
                "Replay MiB",
                "Source B",
                "Object B",
            ],
        )
        for name, runs in items.items():
            ok = normal(runs)

            def times(stage, runs=runs, ok=ok):
                if (
                    ok
                    or all(r["build"]["status"] == "ok" for r in runs)
                    and stage == "build"
                ):
                    return spread(metric(runs, stage, "wall_s"))
                return ", ".join(r.get(stage, {}).get("status", "—") for r in runs)

            row(
                name,
                times("build"),
                spread(metric(runs, "profile_s", "type checking")) if ok else "—",
                times("replay"),
                *[
                    spread(metric(runs, t, "peak_KiB", 1024), 0)
                    for t in ("build", "replay")
                ],
                runs[0]["source_B"],
                int(median(r["olean_B"] for r in runs)) if ok else "—",
            )
        lines.append("")
    header(
        "Lean profile",
        [
            "Group",
            "Case",
            "Initialization",
            "Import",
            "Parsing",
            "Elaboration",
            "Interpretation",
            "Type checking",
            "Object serialization",
        ],
    )
    for group, items in batches.items():
        for name, runs in items.items():
            if normal(runs) and not name.startswith("imports"):
                row(
                    group,
                    name,
                    *[
                        spread(metric(runs, "profile_s", k))
                        for k in (
                            "initialization",
                            "import",
                            "parsing",
                            "elaboration",
                            "interpretation",
                            "type checking",
                            ".olean serialization",
                        )
                    ],
                )
    lines.extend(
        [
            "",
            "Profiler counters can overlap. They are rounded by Lean. Type checking includes reduction.",
            "",
        ]
    )
    header(
        "Producer phases in milliseconds",
        [
            "Case",
            "Grid and channels",
            "Packing and text",
            "Gaps and conclusion",
            "Snapshot",
        ],
    )
    for name, c in cases.items():
        if "phases" in c:
            row(
                name,
                *[
                    spread([1000 * r[k] for r in c["phases"]["samples"]])
                    for k in (
                        "grid_channels_s",
                        "pack_text_s",
                        "gaps_text_s",
                        "snapshot_s",
                    )
                ],
            )
    lines.extend(
        [
            "",
            "Forced convolution path. Output must match the timed file byte for byte. The planner is timed in the next table.",
            "",
        ]
    )
    header(
        "Generation and word sizes",
        [
            "Case",
            "Generate ms",
            "Save ms",
            "Producer high water MiB",
            "Comparison bits per column",
            "Short bits",
            "Right bits",
            "Convolution slots in bits",
            "Block products at most",
        ],
    )
    for name, c in cases.items():
        g = c["generation"]
        if g["status"] != "ok":
            continue
        row(
            name,
            spread([1000 * x for x in g["generation_s"]]),
            spread([1000 * x for x in g["save_s"]]),
            round(g["producer_peak_KiB"] / 1024) if "producer_peak_KiB" in g else "—",
            c.get("comparison_stride", "—"),
            c["stride"] * c["block"] if "block" in c else "—",
            c.get("rhs_bits", "—"),
            c.get("long_bits", "—"),
            c.get("block_products_upper", "—"),
        )
    lines.extend(
        [
            "",
            (
                "Generation includes in-memory serialization. Saving times file writes without fsync. "
                "The producer high water can include prior cases in the same process. Cases absent from the Lean tables are generation or identity checks only."
            ),
            "",
        ]
    )
    header("Ineligible witnesses", ["Case", "Producer failure"])
    for name, c in cases.items():
        if "reason" in c["generation"]:
            row(name, c["generation"]["reason"])
    lines.append("")
    header(
        "Reachable generated expressions",
        [
            "Case",
            "Declarations",
            "Theorems",
            "All nodes",
            "Theorem bodies",
            "Final body",
        ],
    )
    for name, x in data["expr"].items():
        row(
            name,
            *[x[k] for k in ("decls", "theorems", "all", "thmBodies", "finalBody")],
        )
    lines.append("")
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--collect", type=Path)
    mode.add_argument("--compare-preparation", type=Path)
    parser.add_argument("--out", type=Path, default=PUBLISHED)
    args = parser.parse_args()
    output = args.out
    data = (
        collect(args.collect.resolve()) if args.collect else read(output / "study.json")
    )
    validate(data)
    if args.compare_preparation:
        compare_preparation(args.compare_preparation, data)
    tables = render(data)
    if args.collect:
        output.mkdir(parents=True, exist_ok=True)
        (output / "study.json").write_text(json.dumps(data, indent=2) + "\n")
        (output / "tables.md").write_text(tables)
    else:
        require((output / "tables.md").read_text() == tables, "stale tables")
