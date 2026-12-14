"""Fresh single-module checks. Run from the repository root under taskset."""

import hashlib
import json
import os
import re
import sys
import tomllib
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from dense_replay import phase


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def measure(case, data, i, lake=True):
    method, n, key = case.name.split("-")
    d = data / n
    src = case / "Case.lean"
    row = {
        "method": method,
        "n": int(n),
        "output": key,
        "rep": i,
        "source_bytes": src.stat().st_size,
        "sha256": digest(src),
        "files": {f: digest(d / f) for f in ("A", "B", key)},
        "generation_s": tomllib.loads((case / "generation.toml").read_text())[
            "samples"
        ],
        "cpu": sorted(os.sched_getaffinity(0)),
    }
    row.update(
        {
            k: v
            for k, v in tomllib.loads((case / "generation.toml").read_text()).items()
            if k != "samples"
        }
    )
    payloads = sorted(p for p in case.iterdir() if p.suffix in (".a7", ".bin"))
    if payloads:
        row.update(
            payload_bytes=sum(p.stat().st_size for p in payloads),
            payload_hashes={p.name: digest(p) for p in payloads},
        )
    env = dict(
        os.environ,
        LEAN_PATH=str(case) + os.pathsep + os.getenv("LEAN_PATH", ""),
        LEAN_NUM_THREADS="1",
    )
    limits = SimpleNamespace(timeout=60 if method == "norm" else 360, memory_mib=3900)
    for stage, cmd in [
        (
            "build",
            [
                "lean",
                "--profile",
                "-Dprofiler.threshold=999999",
                "-DwarningAsError=true",
                "-R",
                str(case),
                "-o",
                str(case / "Case.olean"),
                str(src),
            ],
        ),
        ("replay", ["leanchecker", "Case"]),
    ]:
        tag = stage + str(i)
        status, wall, rss = phase(
            case, tag, ["lake", "env", *cmd] if lake else cmd, limits, env
        )
        if status != "ok":
            return dict(row, status=stage + "-" + status)
        row[stage + "_s"] = float(wall)
        row[stage + "_KiB"] = int(rss)
        if stage == "build":
            log = (case / (tag + ".log")).read_text()
            reports = re.findall(
                r"\.result' depends on axioms: \[(.*?)\]", log, re.DOTALL
            )
            if not reports or any(
                set(r.replace(",", " ").split())
                != {"propext", "Classical.choice", "Quot.sound"}
                for r in reports
            ):
                raise ValueError(log[-1200:])
            row["axioms"] = reports
            row["olean_bytes"] = (case / "Case.olean").stat().st_size
            for label in ("elaboration", "type checking", "parsing", "import"):
                m = re.search(
                    r"^\s+" + label + r" ([.\d]+)(s|ms|us|μs)$", log, re.MULTILINE
                )
                if m:
                    row[label.replace(" ", "_") + "_s"] = (
                        float(m[1]) * {"s": 1, "ms": 1e-3, "us": 1e-6, "μs": 1e-6}[m[2]]
                    )
    return dict(row, status="ok")


if __name__ == "__main__":
    data, base = (Path(p).resolve() for p in sys.argv[1:3])
    for i in range(1, int(sys.argv[3]) + 1):
        for spec in sys.argv[4:]:
            file = base / spec / f"run{i}.json"
            if file.exists():
                continue
            print(i, spec, flush=True)
            row = measure(base / spec, data, i)
            file.write_text(json.dumps(row, indent=2) + "\n")
            print(row["status"], row.get("build_s"), row.get("replay_s"), flush=True)
