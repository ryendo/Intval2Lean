"""Reproduce explicit-output experiments from a clean checkout with prebuilt imports."""

import argparse
import os
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path

from audit import digest
from direct import direct
from fixtures import generate

HERE = Path(__file__).resolve().parent
BASE = "fa48dedc95b931010f06307a9d3058742c3de8ba"
SMALL = (8, 16, 32, 64, 128)
LARGE = (256, 512, 1024)
BLOCK = {n: f"balancedk8b14r{8 if n == 1024 else 16}-{n}-ia" for n in LARGE}
FORCED = {**{n: f"balancedk8b14r32-{n}-ia" for n in (32, 64, 128)}, **BLOCK}
CONTROLS = ["old-8-ia", "old-32-ia", "old-128-ia", "new-128-ia"]
IMPORTS = dict(
    zip(
        ("packed", "structural", "kernel", "fused"),
        CONTROLS[:3] + ["residuek8b14r32-128-ia"],
    )
)
# scratch subdirectory, repetitions, per-stage seconds, RSS cap in MiB, ordered cases
GROUPS = {
    "main": (
        "final",
        3,
        90,
        3456,
        ["imports" + c for c in CONTROLS]
        + [f"{m}-{n}-ia" for n in reversed(SMALL) for m in ("old", "new")],
    ),
    "limits": (
        "limit",
        2,
        90,
        3456,
        [c for n in LARGE for c in (f"old-{n}-ia", BLOCK[n])],
    ),
    "extended": ("", 3, 540, 4700, list(BLOCK.values())),
    "forced256": ("k256", 2, 250, 3456, ["direct-256-ia", BLOCK[256]]),
    "arithmetic": (
        "",
        3,
        90,
        3456,
        [
            m + "-128-ia"
            for m in (
                "direct",
                "signedk8b14r32",
                "residuek8b14r8",
                "residuek8b14r16",
                "residuek8b14r128",
                "balancedSignedk8b14r32",
                "balancedk4b14r32",
                "balancedk8b14r32",
                "balancedk16b14r32",
            )
        ],
    ),
    "ordinary": (
        "",
        3,
        90,
        3456,
        [
            c
            for n in (128, 64, 32, 16)
            for c in (f"old-{n}-ia", f"residuek8b{20 if n == 16 else 14}r32-{n}-ia")
        ]
        + [
            "old-8-ia",
            "importsfused",
            "importskernel",
            "importsstructural",
            "importspacked",
        ],
    ),
    "ordinaryLarge": ("", 1, 90, 3456, [f"residuek8b14r16-{n}-ia" for n in LARGE]),
    "sensitivity1024": ("", 2, 300, 4700, ["balancedk16b14r8-1024-ia"]),
    "paired512": ("pair512", 3, 180, 3800, [BLOCK[512], "balancedk16b14r16-512-ia"]),
    "sensitivity512": (
        "",
        2,
        180,
        3800,
        [
            "balancedk4b14r16-512-ia",
            "balancedk16b14r16-512-ia",
            "balancedk8b13r16-512-ia",
            "balancedk8b14r8-512-ia",
        ],
    ),
    "explicit": ("terms", 3, 90, 3456, ["dense-8-wide", "adaptive-8-wide"]),
    "conditions": (
        "",
        3,
        90,
        3456,
        [
            "old-32-point",
            "balancedk8b4r32-32-point",
            "balancedk8b4r32-128-point",
            "zerok8b4r32-32-point",
            "zerok8b4r32-128-point",
            "old-8-wide",
            "adaptive-8-wide",
            "literal-8-wide",
            "old-16-narrow",
            "adaptive-16-narrow",
            "old-16-cross",
            "adaptive-16-cross",
            "adaptive-8-ia",
        ],
    ),
}
GRID_TESTS = [f"residuek8b{b}r32-128-ia" for b in range(10, 14)] + [
    "residuek8b20r32-8-ia",
    "balancedk8b14r32-16-cross",
]
GRID_TESTS += [
    "balancedk8b12r16-512-ia",
    "balancedk8b12r8-1024-ia",
    "balancedk8b13r8-1024-ia",
]
EXTRA = (
    [
        "signedk8b14r32-256-ia",
        "residuek8b14r32-256-ia",
        "balancedk8b20r32-16-ia",
        "balancedk8b14r16-128-ia",
    ]
    + [f"{m}-{n}-ia" for m in ("direct", "signedk8b14r32") for n in (32, 64)]
    + [f"{m}k{k}b14r32-128-ia" for m in ("signed", "residue") for k in (4, 16)]
)


def specs():
    all_cases = {
        case
        for group in GROUPS.values()
        for case in group[-1]
        if not case.startswith("imports")
    }
    return sorted(
        all_cases.union(
            GRID_TESTS, EXTRA, FORCED.values(), (f"new-{n}-ia" for n in LARGE)
        )
    )


def call(*cmd):
    print(*cmd, flush=True)
    subprocess.run(cmd, check=True)


def prepare(root):
    root.mkdir(parents=True, exist_ok=True)
    base = root / "base"
    base.mkdir()
    subprocess.run(
        ["tar", "-x", "-C", base],
        input=subprocess.check_output(["git", "archive", BASE]),
        check=True,
    )
    data = root / "data"
    shutil.copytree(HERE.parent / "results/kernel2/fixtures", data)
    call(
        "julia",
        "--project=benchmark",
        HERE.parent / "product/inputs.jl",
        "sample",
        data,
        "1",
        *map(str, LARGE),
    )
    for n, key in (
        (8, "wide"),
        (16, "narrow"),
        (16, "cross"),
        (32, "point"),
        (128, "point"),
    ):
        generate(root, n, key)
    (root / "study").mkdir()
    direct(root)
    for previous in (True, False):
        names = [
            x
            for x in specs()
            if not x.startswith("literal")
            and x.startswith(("old-", "direct-")) == previous
        ]
        call(
            "julia",
            f"--project={base if previous else '.'}",
            HERE / "generate.jl",
            root,
            *names,
        )
    call("julia", "--project=.", HERE / "phases.jl", root)
    call(sys.executable, HERE / "audit.py", root)


def materialize(root, group):
    path, trials, seconds, mib, names = GROUPS[group]
    source = root / "study"
    for name in names:
        dest = root / path / "study" / name
        dest.mkdir(exist_ok=True, parents=True)
        if name.startswith("imports"):
            suffix = name.removeprefix("imports")
            original = IMPORTS.get(suffix, suffix)
            with (source / original / "Case.lean").open() as f:
                imports = "".join(line for line in f if line.startswith("import "))
            (dest / "Case.lean").write_text(imports)
        elif path:
            for file in ("Case.lean", "generation.toml"):
                src = source / name / file
                if (dest / file).exists():
                    if digest(src) != digest(dest / file):
                        raise ValueError(dest)
                else:
                    os.link(src, dest / file)
        if not name.startswith("imports"):
            meta = tomllib.loads((dest / "generation.toml").read_text())
            if meta["status"] != "ok":
                raise ValueError(f"ineligible {name}")
    call(
        sys.executable,
        HERE / "run.py",
        root / path,
        *names,
        "--trials",
        str(trials),
        "--timeout",
        str(seconds),
        "--memory",
        str(mib),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path)
    parser.add_argument("stages", nargs="+", choices=["prepare", *GROUPS, "all"])
    args = parser.parse_args()
    if not os.environ.get("LEAN_PATH") or len(os.sched_getaffinity(0)) != 1:
        parser.error("use taskset and lake env")
    root = args.root.resolve()
    for stage in ["prepare", *GROUPS] if args.stages == ["all"] else args.stages:
        if stage == "prepare":
            prepare(root)
        else:
            materialize(root, stage)
    if args.stages == ["all"]:
        call(sys.executable, HERE / "batch.py", root)
        call(sys.executable, HERE / "check.py", root)
