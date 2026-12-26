"""Measure exact-module replay of a fresh successful leanchecker input."""
import argparse
import json
import os
from pathlib import Path
import sys

# Same process timer as the baseline.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kernel3"))
from run import run, sha


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("launcher", type=Path)
    ap.add_argument("case", type=Path)
    ap.add_argument("--trials", type=int, default=3)
    ap.add_argument("--timeout", type=int, default=25)
    ap.add_argument("--memory", type=int, default=2016)
    a = ap.parse_args()
    d = a.case.resolve()
    if a.trials < 1:
        ap.error("positive number of trials required")
    fresh = json.loads((d / f"run{a.trials}.json").read_text())
    if fresh["replay"]["status"] != "ok" or fresh["source"] != sha(d / "Case.lean"):
        raise RuntimeError("run the standard check on the same source first")
    if not (d / "Case.olean").is_file():
        raise RuntimeError("missing Case.olean")
    before = sha(d / "Case.olean")
    exe = a.launcher.resolve(strict=True)
    results = []
    for t in range(1, a.trials+1):
        log = d / f"direct{t}.log"
        if log.exists():
            raise FileExistsError(log)
        result = run(d, [exe, "Case"], log, a.timeout, a.memory)
        if result["status"] != "ok" or log.read_text().strip() != "replayed Case":
            raise RuntimeError(f"failed replay: {result}")
        print(d.name, t, result, flush=True)
        results.append(result)
    if before != sha(d / "Case.olean"):
        raise RuntimeError("object changed during replay")
    info = dict(cpu=sorted(os.sched_getaffinity(0)), measured=results, object_sha256=before,
                driver_sha256=sha(exe.with_name("ReplayOne.lean")), source=fresh["source"])
    (d / "direct.json").write_text(json.dumps(info, indent=2) + "\n")


if __name__ == "__main__":
    main()
