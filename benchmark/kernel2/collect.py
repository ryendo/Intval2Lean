"""Collect successful audits, exact fixture readbacks, censored attempts and raw times."""

import csv
import json
import platform
import re
import shutil
import sys
import tomllib
from pathlib import Path

from measure import digest
from readback import audit

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "product"))
from run import formula_rows, git, output
from study import ORDERS, cases


def collect(root, out):
    out.mkdir(exist_ok=True, parents=True)

    def load(p):
        return json.loads(p.read_text())

    def rows(p):
        return list(csv.DictReader(p.open(), delimiter="\t"))

    def trial(d, i):
        r = load(d / f"run{i}.json")
        if digest(d / "Case.lean") != r["sha256"]:
            raise ValueError(d)
        for f, h in r.get("payload_hashes", {}).items():
            if digest(d / f) != h:
                raise ValueError(f)
        for f, h in r["files"].items():
            if digest(root / "data" / str(r["n"]) / f) != h:
                raise ValueError(f)
        if r["status"] == "ok":
            for stage in ("build", "replay"):
                time, rss = (d / f"{stage}{i}.time").read_text().split()
                if (float(time), int(rss)) != (r[stage + "_s"], r[stage + "_KiB"]):
                    raise ValueError(d)
            if (
                any(
                    set(a.split(", ")) != {"propext", "Classical.choice", "Quot.sound"}
                    for a in r["axioms"]
                )
                or not r["axioms"]
            ):
                raise ValueError(d)
        elif r["method"] not in ("norm", "dense"):
            raise ValueError((d, r["status"]))
        return r

    def collect_cases(folder, counts, readback=False):
        results = {}
        for name, n in sorted(counts.items()):
            d = folder / name
            trials = [trial(d, i) for i in range(1, n + 1)]
            if folder.name != "base" and trials[0]["sha256"] != base[name]["sha256"]:
                raise ValueError("changed source " + name)
            common = {
                k: v
                for k, v in trials[0].items()
                if k not in ("rep", "status")
                and all(t.get(k) == v for t in trials)
                and k
                not in (
                    "build_s",
                    "replay_s",
                    "build_KiB",
                    "replay_KiB",
                    "parsing_s",
                    "import_s",
                    "elaboration_s",
                    "type_checking_s",
                )
            }
            common["runs"] = [
                {k: v for k, v in t.items() if k not in common} for t in trials
            ]
            if readback:
                count = audit(d, root / "data")
                if count:
                    common["endpoints_read"] = count
            results[name] = common
        return results

    base = collect_cases(root / "base", cases(), True)
    paired = collect_cases(
        root / "paired", {p.name: 3 for p in (root / "paired").iterdir() if p.is_dir()}
    )
    versions = {}
    for label in ("pin", "new"):
        path = root / "versions" / label
        versions[label] = dict(
            load(path / "version.json"),
            cases=collect_cases(
                path, {m + "-32-ia": 3 for m in ("packed", "structural", "inline8")}
            ),
        )
    for name, r in base.items():
        if not name.startswith("auto-"):
            continue
        selected = {32: "structural", 64: "structural", 128: "inline8"}.get(
            r["n"], "packed"
        )
        if base[name.replace("auto", selected)]["sha256"] != r["sha256"]:
            raise ValueError("selection " + name)
        r["selected"] = selected
    numerical = load(root / "numerical/sample.json")
    for n in ORDERS:
        dest = out / "fixtures" / str(n)
        dest.mkdir(parents=True, exist_ok=True)
        for f in ("A", "B", "ia", "kv", "dot", "ia.times", "kv.times"):
            src = root / "numerical" / str(n) / f
            if src.exists():
                shutil.copyfile(src, dest / f)
    contracts = re.findall(
        r"^matched (\w+) (\d+) fixtures, (\d+) theorem types in both directions",
        (root / "regression.log").read_text(),
        re.MULTILINE,
    )
    if len(contracts) != 9:
        raise ValueError("incomplete type comparison")
    build_files = [
        f
        for path in ["Intval2Lean", "src", "ext"]
        for f in Path(path).rglob("*")
        if f.suffix in (".lean", ".jl")
    ]
    build_files.extend(
        map(
            Path,
            (
                "Intval2Lean.lean",
                "lake-manifest.json",
                "lean-toolchain",
                "Project.toml",
                "benchmark/Manifest.toml",
            ),
        )
    )
    meta = {
        "baseline": "cffd9d9233839d7594a9645fd3c2b98070f0229f",
        "sources": {str(f): digest(f) for f in sorted(build_files)},
        "cpu": re.search(
            r"^model name\s*:\s*(.+)", Path("/proc/cpuinfo").read_text(), re.MULTILINE
        )[1],
        "os": platform.freedesktop_os_release()["PRETTY_NAME"],
        "kernel": platform.release(),
        "ram_KiB": int(Path("/proc/meminfo").read_text().split()[1]),
        "lean": output("lean", "--version"),
        "mathlib": git(".lake/packages/mathlib", "rev-parse", "HEAD"),
        "leancert": git(".lake/packages/LeanCert", "rev-parse", "HEAD"),
        "lean_workers": 1,
        "baseline_julia": tomllib.loads((root / "data/julia.toml").read_text()),
        "timeout_s": 360,
        "norm_limit_s": 60,
        "rss_limit_MiB": 3900,
    }
    results = {
        "environment": meta,
        "base": base,
        "paired": paired,
        "versions": versions,
        "grids": rows(root / "grids.tsv"),
        "structured": formula_rows(root / "formula"),
        "numerical": numerical,
        "contracts": contracts,
        "quality": tomllib.loads((root / "quality/measurements.toml").read_text())[
            "measurements"
        ],
    }
    (out / "study.json").write_text(
        json.dumps(results, indent=2, sort_keys=True) + "\n"
    )
    for name in ("batch-times", "session-times", "op/operation-times"):
        shutil.copyfile(
            root / (name + ".tsv"), out.parent.parent / Path(name + ".tsv").name
        )
    log = (root / "scope.log").read_text()
    scope = log[log.index("case\tsource_bytes") :]
    if len(scope.splitlines()) != 19:
        raise ValueError("check scope log")
    (out.parent.parent / "scope-times.tsv").write_text(scope)


if __name__ == "__main__":
    collect(Path(sys.argv[1]), Path("benchmark/results/kernel2"))
