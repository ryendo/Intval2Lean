"""Measure a batch of three independent submitted products with identical imports."""

import json
import os
import sys
from pathlib import Path

from run import measure, sha

ORDERS = (32, 64, 128)
NAMES = [f"new-{n}-ia" for n in ORDERS]
LABELS = [f"Order{n}" for n in ORDERS]


def prepare(root):
    out = root / "batch"
    out.mkdir()
    body = []
    for case, label in zip(NAMES, LABELS):
        dest = out / case
        dest.mkdir()
        path = root / "study" / case / "Case.lean"
        src = path.read_text()
        if sha(path) != json.loads((path.parent / "read.json").read_text())["source"]:
            raise ValueError("source changed")
        os.link(path, dest / "Case.lean")
        imports, cmds = src.split("\n\n", 1)
        if not body:
            body.append(imports)
        if imports != body[0] or cmds.count("Case_Study") != 2:
            raise ValueError(case)
        body.append(cmds.replace("Case_Study", "Case_" + label))
    (out / "batch").mkdir()
    (out / "batch/Case.lean").write_text("\n\n".join(body))
    return out


def main(root):
    if not os.environ.get("LEAN_PATH") or len(os.sched_getaffinity(0)) != 1:
        raise ValueError("use lake env taskset")
    out = prepare(root)
    results = []
    for trial in range(1, 4):
        record = {}
        for name in [*NAMES, "batch"][:: 1 if trial % 2 else -1]:
            claims = LABELS if name == "batch" else ["Study"]
            row = measure(out / name, trial, 90, 3456, claims=claims)
            print(name, row["build"], row.get("replay"), flush=True)
            record[name] = row
        results.append(record)
        (out / "runs.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
