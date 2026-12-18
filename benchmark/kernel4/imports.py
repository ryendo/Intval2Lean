"""Matched startup controls using precisely the import lines of each method."""

import json
import sys
from pathlib import Path

sys.path.insert(1, str(Path(__file__).resolve().parents[1] / "kernel3"))
from run import measure


def imports(root):
    for name in ("k8", "thin", "zip"):
        header = (
            (root / "study" / (name + "-8") / "Case.lean").read_text().split("\n\n")[0]
        )
        assert all(
            line.startswith("import Intval2Lean.") for line in header.splitlines()
        )
        d = root / "imports" / name
        d.mkdir(exist_ok=True, parents=True)
        (d / "Case.lean").write_text(header + "\n")
        for t in [1, 2]:
            dest = d / f"run{t}.json"
            if not dest.exists():
                dest.write_text(
                    json.dumps(measure(d, t, 72, 3550, control=True), indent=2) + "\n"
                )


if __name__ == "__main__":
    imports(Path(sys.argv[1]).resolve())
