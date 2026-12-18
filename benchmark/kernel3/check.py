"""Replay library modules, count reachable expressions, and check literal binding."""

import os
import subprocess
import sys
from pathlib import Path

from report import COUNTS, HERE


def main(root):
    subprocess.run(["lean", "-DwarningAsError=true", HERE / "Audit.lean"], check=True)
    for module in (
        "ConvolutionKernel",
        "ConvolutionNatural",
        "ConvolutionEnclosure",
        "DirectedGrid",
        "Fused",
        "ZeroChannel",
        "HexWord",
    ):
        print("replay", module, flush=True)
        subprocess.run(["leanchecker", "Intval2Lean." + module], check=True)
    for name in COUNTS:
        env = dict(
            os.environ,
            LEAN_PATH=str(root / "study" / name) + os.pathsep + os.environ["LEAN_PATH"],
        )
        with (root / f"nodes-{name}.log").open("w") as f:
            subprocess.run(
                ["lean", "-DwarningAsError=true", HERE / "Count.lean"],
                env=env,
                stdout=f,
                check=True,
            )
    for script in ("binding.py", "literals.py"):
        subprocess.run([sys.executable, HERE / script, root], check=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
