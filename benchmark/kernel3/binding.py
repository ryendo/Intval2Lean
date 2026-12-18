"""Transport each result to the same independent literal claim after timing."""

import argparse
import os
import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(1, str(Path(__file__).resolve().parents[1] / "product"))
from proofs import comparison


def bind(root):
    for case in ("literal", "dense", "old", "adaptive"):
        base = (
            root / ("terms" if case == "dense" else "") / "study" / (case + "-8-wide")
        )
        dest = root / "binding" / case
        dest.mkdir(exist_ok=True, parents=True)
        for key in ("A", "B", "wide"):
            shutil.copyfile(root / "data/8/wide" / key, dest / key)
        comparison(dest, 8, "wide", ["Case"])
        src = dest / "Compare.lean"
        src.write_text(src.read_text().replace("Case_Case.", "Case_Study."))
        env = dict(
            os.environ,
            LEAN_PATH=os.pathsep.join([str(base), str(dest), os.environ["LEAN_PATH"]]),
        )
        print(case, flush=True)
        subprocess.run(
            [
                "lean",
                "-DwarningAsError=true",
                "-R",
                dest,
                "-o",
                dest / "Compare.olean",
                src,
            ],
            check=True,
            env=env,
        )
        subprocess.run(["leanchecker", "Compare"], check=True, env=env)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("root", type=Path)
    bind(ap.parse_args().root.resolve())
