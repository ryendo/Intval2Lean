"""Time consecutive replays without re-importing the environment."""
import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
from statistics import median
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kernel3"))
from run import run, sha


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("launcher", type=Path)
    ap.add_argument("work", type=Path)
    ap.add_argument("cases", nargs="+", help="case names in replay order")
    ap.add_argument("--timeout", type=int, default=25)
    ap.add_argument("--memory", type=int, default=2016)
    args = ap.parse_args()
    d = args.work / "study"
    exe = args.launcher.resolve(strict=True)
    log = args.work / "batch.log"
    results = args.work / "batch.json"
    if log.exists() or results.exists():
        raise FileExistsError("batch results already exist")
    objects = {}
    for key in dict.fromkeys(args.cases):
        case = d / key
        source = sha(case / "Case.lean")
        records = [json.loads(p.read_text()) for p in case.glob("run*.json")]
        if not records or not all(r["source"] == source and r["replay"]["status"] == "ok"
                                  for r in records):
            raise ValueError(f"run standard checks on {key} first")
        obj = case / "Case.olean"
        objects[key] = dict(source=source, object_sha256=sha(obj))
    paths = [d / key / "Case.olean" for key in args.cases]
    timing = run(d.resolve(), [exe, *paths], log, args.timeout, args.memory)
    if timing["status"] != "ok":
        raise RuntimeError(log.read_text()[-800:])
    for key, hashes in objects.items():
        if sha(d / key / "Case.olean") != hashes["object_sha256"]:
            raise RuntimeError(f"{key} changed during replay")
    rows, samples = [], defaultdict(list)
    for i, (key, path, line) in enumerate(zip(args.cases, paths, log.read_text().splitlines(), strict=True)):
        status, name, imports, replay = line.split("\t")
        if status != "ok" or name != str(path) or (int(imports) > 0) != (i == 0) or int(replay) <= 0:
            raise ValueError(line)
        rows.append(dict(key=key, import_ns=int(imports), read_replay_audit_ns=int(replay)))
        if i:
            samples[key].append(int(replay))
    output = dict(cpu=sorted(os.sched_getaffinity(0)), timing=timing, sources=objects, rows=rows,
                  driver_sha256=sha(Path(__file__).with_name("ReplayBatch.lean")),
                  warm_median_s={k: median(v) * 1e-9 for k, v in samples.items()})
    results.write_text(json.dumps(output, indent=2) + "\n")
    print(timing, output["warm_median_s"])


if __name__ == "__main__":
    main()
