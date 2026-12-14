"""Regenerate the explicit-output study, using one CPU and fresh Lean processes."""

import os
import shutil
import subprocess
import sys
from itertools import product
from pathlib import Path

from measure import digest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "product"))
from proofs import direct

ORDERS = (8, 16, 32, 64, 128)
PACKED = ("kernel", "biased", "hybrid", "derived", "structural")


def cases():
    count = {
        f"{method}-{n}-ia": 3
        for method, n in product(("packed", *PACKED, "auto"), ORDERS)
    }
    count.update(
        {f"{m}-8-dot": 3 for m in ("direct", "dense", "packed", *PACKED, "auto")}
    )
    count.update({"norm-8-dot": 1, "dense-8-ia": 3, "dense-16-ia": 1})
    count.update({f"inline8-{n}-ia": 3 for n in (32, 64, 128)})
    for n in (16, 32, 64, 128):
        for m, k in product("efg", (4, 8, 16, 32, 64, 128)):
            if k <= n:
                count[f"{m}{k}-{n}-ia"] = 3
    return count


def prepare(root):
    data, base = root / "data", root / "base"
    data.mkdir(parents=True)
    base.mkdir()
    subprocess.run(
        [
            "julia",
            "--project=benchmark",
            HERE.parent / "product/inputs.jl",
            "sample",
            data,
            "9",
            *map(str, ORDERS),
        ],
        check=True,
    )
    for name in ("Direct", "Norm"):
        out = base / (name.lower() + "-8-dot")
        out.mkdir()
        direct(data / "8", 8, name)
        (data / "8" / (name + ".lean")).rename(out / "Case.lean")
        (out / "generation.toml").write_text("samples=[]")
    return data, base


def run(root):
    data, base = prepare(root)
    counts = cases()
    for before in (True, False):
        names = [
            s
            for s in counts
            if s.startswith(("packed-", "dense-", "direct-", "norm-")) == before
        ]
        subprocess.run(
            [
                "julia",
                "--project=benchmark",
                HERE / "generate.jl",
                data,
                base,
                *[s for s in names if not (base / s).exists()],
            ],
            check=True,
        )
        for n in (1, 2, 3):
            order = names if n % 2 else names[::-1]
            subprocess.run(
                [
                    sys.executable,
                    HERE / "measure.py",
                    data,
                    base,
                    str(n),
                    *[s for s in order if counts[s] >= n],
                ],
                check=True,
            )


def paired(root):
    # Alternate execution order. Each case has its own object directory.
    base = root / "paired"
    base.mkdir()
    names = [
        "packed-32-ia",
        "auto-32-ia",
        "packed-64-ia",
        "auto-64-ia",
        "packed-128-ia",
        "structural-128-ia",
        "auto-128-ia",
    ]
    for s in names:
        (base / s).mkdir()
        for file in ("Case.lean", "generation.toml"):
            shutil.copyfile(root / "base" / s / file, base / s / file)
        if digest(base / s / "Case.lean") != digest(root / "base" / s / "Case.lean"):
            raise ValueError(s)
    for i in (1, 2, 3):
        subprocess.run(
            [
                sys.executable,
                HERE / "measure.py",
                root / "data",
                base,
                str(i),
                *(names if i % 2 else names[::-1]),
            ],
            check=True,
        )


if __name__ == "__main__":
    if len(os.sched_getaffinity(0)) != 1:
        raise SystemExit("Select one logical CPU with taskset")
    {"run": run, "paired": paired}[sys.argv[1]](Path(sys.argv[2]).resolve())
