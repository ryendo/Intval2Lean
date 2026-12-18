"""Compare the olean payloads to independent byte streams after measurement."""

import os
import re
import subprocess
import sys
from pathlib import Path
from tempfile import NamedTemporaryFile

from audit import digest
from study import FORCED, HERE


def audit(root, n):
    d = (
        root
        / ("final" if n <= 128 else "")
        / "study"
        / (f"new-{n}-ia" if n <= 128 else FORCED[n])
    )
    src = (d / "Case.lean").read_text()
    entries = re.findall(r"private def entries\d+ .*? := \[\n([^\]]*)\]", src)
    steps = re.search(r"def spreadSteps .*? := \[([^\]]*)\]", src)[1]
    right = re.search(r"private def rightWords .*? := \[\n([^\]]*)\]", src)[1]
    gaps = re.findall(r'hex_payload% \d+ "([0-9a-f]*)"', src)
    if len(gaps) != 3:
        raise ValueError(n)
    with NamedTemporaryFile(dir=root) as f:

        def emit(value):
            f.write(value.to_bytes(8, "little"))

        emit(len(entries))
        for s in [steps, right, *entries]:
            nums = re.findall(r"0x[0-9a-f]+|\d+", s)
            emit(len(nums))
            for x in nums:
                v = int(x, 0)
                count = max(1, (v.bit_length() + 63) // 64)
                emit(count)
                f.write(v.to_bytes(8 * count, "little"))
        for gap in gaps:
            emit(len(gap))
            f.write(gap.encode("ascii"))
        f.flush()
        env = dict(
            os.environ,
            REFERENCE=f.name,
            LEAN_PATH=str(d) + os.pathsep + os.environ["LEAN_PATH"],
        )
        raw = subprocess.check_output(
            ["lean", "-DwarningAsError=true", HERE / "Literals.lean"],
            env=env,
            text=True,
        )
        print(n, raw, flush=True)
        return {
            "source": digest(d / "Case.lean"),
            "words": int(re.search(r"(\d+) matched", raw)[1]),
            "gaps": 3,
        }


if __name__ == "__main__":
    import json

    root = Path(sys.argv[1]).resolve()
    try:
        records = {
            n: audit(root, n) for n in (list(map(int, sys.argv[2:])) or sorted(FORCED))
        }
    except subprocess.CalledProcessError as e:
        print(e.stdout[:1500])
        raise
    (root / "literals.json").write_text(json.dumps(records, indent=2) + "\n")
