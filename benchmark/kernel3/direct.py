"""Specialize the literal scalar proof to exactly the same wide intervals."""

import sys
import time
from pathlib import Path

product = Path(__file__).resolve().parents[1] / "product"
sys.path.insert(1, str(product))
from proofs import boxes


def direct(root):
    d = root / "study" / "literal-8-wide"
    d.mkdir()
    template = (product / "direct.lean.in").read_text()
    times, save = [], []
    for _ in range(4):
        start = time.monotonic()
        data = boxes(root / "data" / "8" / "wide", "wide", 8)
        src = (
            template.replace("@NAME@", "Study")
            .replace("@BOXES@", data)
            .replace("@CHECK@", "decide +kernel")
        )
        times.append(time.monotonic() - start)
        start = time.monotonic()
        (d / "Case.lean").write_text(src)
        save.append(time.monotonic() - start)
    (d / "generation.toml").write_text(
        f'status = "ok"\nproducer = "Python"\ngeneration_s = {times[1:]}\nsave_s = {save[1:]}\n'
    )


if __name__ == "__main__":
    direct(Path(sys.argv[1]))
