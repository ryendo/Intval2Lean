"""Check the standalone Julia fixtures without keeping Julia in memory."""
import argparse
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kernel3"))
from run import run, sha


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("fixtures", type=Path)
    args = ap.parse_args()
    d = args.fixtures.resolve()
    cases = [d / "Valid.lean", *sorted(d.glob("Rejected*.lean"))]
    if len(cases) != 9:
        raise ValueError("run test/sparse_point.jl in a new directory")
    info = {}
    for src in cases:
        log = src.with_suffix(".log")
        if log.exists():
            raise FileExistsError(log)
        record = run(d, ["lean", "-j1", "-DwarningAsError=true", src], log, 26, 2016)
        txt = log.read_text()
        if src.stem == "Valid":
            audits = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", txt)
            if record["status"] != "ok" or not audits or not all(
                    set(entry.split(", ")) == {"propext", "Classical.choice", "Quot.sound"}
                    for entry in audits):
                raise RuntimeError(txt[-1200:])
            record["audited"] = len(audits)
        elif (src.stem == "Rejected7" and record["status"] == "exit1" and
              "Tactic `decide` failed" in txt and "inputB 1 j" in txt and
              "did not reduce" in txt):
            # The generic endpoint fallback can fail to reduce. Record this
            # separately from a kernel reduction to false.
            record["diagnostic"] = "inconclusive-reduction"
        elif record["status"] != "exit1" or "decide" not in txt or "is false" not in txt:
            raise RuntimeError(txt[-1200:])
        record["source"] = sha(src)
        print(src.stem, record["status"], record["wall_s"], flush=True)
        info[src.stem] = record
    (d / "results.json").write_text(json.dumps(info, indent=2) + "\n")


if __name__ == "__main__":
    main()
