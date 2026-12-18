"""Generate, read back, check and replay a fresh study, one process at a time."""

import argparse
import os
import platform
import subprocess
import sys
from pathlib import Path

from imports import imports

BASE = "e70c2a90704582f6a6b4efeccaf48bb64d5688bb"
HERE = Path(__file__).resolve().parent
N = (8, 16, 32, 64, 128, 256, 512, 1024, 2048)
ORDERS = {
    "k8": N,
    "thin": N + (4096,),
    "zip": N + (4096,),
    "hex": (128, 512, 1024),
    "row8": (128, 256, 512),
    "k16": N[4:],
    "k32": N[4:-1],
}


def params(name):
    if name in {"k16-2048", "thin-2048"}:
        return 2, 460, 5070
    if name.endswith("-4096"):
        return 2, 170, 3550
    if name.startswith(("k32-", "k16-")) or name == "k8-1024":
        return 2, 160, 3550
    return 2, 72, 3550


def command(*args):
    print(*args, flush=True)
    subprocess.run(list(map(str, args)), check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--max-order", type=int, default=16, choices=N + (4096,))
    a = parser.parse_args()
    if sys.byteorder != "little":
        raise ValueError("the fixture format requires a little-endian host")
    if "LEAN_PATH" not in os.environ:
        raise ValueError("run inside lake env")
    root = a.work.resolve()
    root.mkdir(parents=True)
    base = root / "base"
    base.mkdir()
    archive = root / "base.tar"
    command("git", "archive", "-o", archive, BASE)
    command("tar", "xf", archive, "-C", base)
    os.environ.update(
        LEAN_NUM_THREADS="1",
        JULIA_NUM_THREADS="1",
        OPENBLAS_NUM_THREADS="1",
        JULIA_LOAD_PATH="@:@stdlib",
        OMP_NUM_THREADS="1",
        PYTHONDONTWRITEBYTECODE="1",
    )
    print(platform.platform(), flush=True)
    for cmd in [
        ["lean", "--version"],
        ["julia", "--version"],
        ["lean", "-DwarningAsError=true", HERE / "Audit.lean"],
        ["lean", "-DwarningAsError=true", HERE / "AlphabetExample.lean"],
    ]:
        command(*cmd)
    for m in [
        "ColumnCover",
        "ColumnMargin",
        "ColumnDelta",
        "Alphabet",
        "MomentProjection",
        "HexWord",
        "RowWords",
    ]:
        command("leanchecker", "Intval2Lean." + m)
    names = [
        f"{m}-{n}" for m, orders in ORDERS.items() for n in orders if n <= a.max_order
    ]
    for old in [True, False]:
        selected = [name for name in names if name.startswith("k") == old]
        for large in [False, True]:
            group = [x for x in selected if x.endswith("-4096") == large]
            if not group:
                continue
            command(
                "julia",
                "--project=" + (str(base) if old else "."),
                "--heap-size-hint=2700M",
                HERE / "generate.jl",
                root,
                *group,
            )
            command(
                sys.executable, HERE / "decode.py", *[root / "study" / x for x in group]
            )
    imports(root)
    for name in names:
        count, limit, mem = params(name)
        command(
            sys.executable,
            HERE.parent / "kernel3/run.py",
            root,
            name,
            "--trials",
            count,
            "--timeout",
            limit,
            "--memory",
            mem,
        )
    command("julia", "--project=.", HERE / "conditions.jl", root)
    command(sys.executable, HERE / "control.py", root)
    command(sys.executable, HERE / "report.py", root, "--max-order", a.max_order)


if __name__ == "__main__":
    main()
