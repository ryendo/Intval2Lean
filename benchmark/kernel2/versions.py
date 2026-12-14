"""Separate experiment. Supply the new Lean installation and a matching built Mathlib package tree."""

import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

from measure import measure

root = Path(sys.argv[1]).resolve()
target = Path(sys.argv[2]).resolve()
packages = Path(sys.argv[3]).resolve()
output = root / "versions"
output.mkdir(exist_ok=True)


def build(mod):
    src = Path(mod.replace(".", "/") + ".lean")
    dest = output / "new" / src.with_suffix(".olean")
    if dest.exists():
        return
    for dep in re.findall(
        r"^import (Intval2Lean\.[A-Za-z0-9_]+)", src.read_text(), re.MULTILINE
    ):
        build(dep)
    dest.parent.mkdir(exist_ok=True, parents=True)
    subprocess.run(["lean", "-o", dest, src], check=True)


env = os.environ.copy()
for label in ("new", "pin"):
    loc = output / label
    loc.mkdir(exist_ok=True)
    if label == "new":
        os.environ.update(
            PATH=str(target / "bin") + ":" + env["PATH"],
            LEAN_PATH=":".join(
                [str(loc)]
                + [
                    str(p / ".lake/build/lib/lean")
                    for p in sorted(packages.iterdir())
                    if p.is_dir()
                ]
            ),
        )
        # Some partial caches omit these three bitwise modules. Never write
        # into another project's package tree.
        for package, module in (("batteries", "Batteries"), ("mathlib", "Mathlib")):
            lib = packages / package / ".lake/build/lib/lean"
            folder = Path(module) / "Data/Nat"
            if (lib / folder / "Bitwise.olean").exists():
                continue
            for directory in [Path(module), Path(module) / "Data", folder]:
                (loc / directory).mkdir(exist_ok=True)
                for f in (lib / directory).iterdir():
                    link = loc / directory / f.name
                    if not link.exists() and f.name not in ("Data", "Nat", "Bitwise"):
                        link.symlink_to(f)
            for name in (
                ["Bitwise/Lemmas", "Bitwise"] if module == "Batteries" else ["Bitwise"]
            ):
                obj = loc / folder / (name + ".olean")
                obj.parent.mkdir(exist_ok=True)
                if not obj.exists():
                    subprocess.run(
                        [
                            "lean",
                            "-R",
                            packages / package,
                            "-o",
                            obj,
                            packages / package / folder / (name + ".lean"),
                        ],
                        check=True,
                    )
        for mod in ("PackedKernel", "BulkRows", "ConvolutionKernel"):
            build("Intval2Lean." + mod)
    else:
        os.environ.update(
            PATH=env["PATH"],
            LEAN_PATH=subprocess.check_output(
                ["lake", "env", "printenv", "LEAN_PATH"], text=True, env=env
            ).strip(),
        )
    meta = {
        "lean": subprocess.check_output(["lean", "--version"], text=True).strip(),
        "mathlib": subprocess.check_output(
            [
                "git",
                "-C",
                (packages if label == "new" else Path(".lake/packages")) / "mathlib",
                "rev-parse",
                "HEAD",
            ],
            text=True,
        ).strip(),
    }
    (loc / "version.json").write_text(json.dumps(meta))
    for i in (1, 2, 3):
        for backend in ("packed", "structural", "inline8"):
            case = loc / (backend + "-32-ia")
            case.mkdir(exist_ok=True)
            for name in ("Case.lean", "generation.toml"):
                shutil.copyfile(root / "base" / case.name / name, case / name)
            file = case / f"run{i}.json"
            if file.exists():
                continue
            row = measure(case, root / "data", i, lake=False)
            print(
                label,
                i,
                backend,
                row["status"],
                row.get("build_s"),
                row.get("replay_s"),
                flush=True,
            )
            file.write_text(json.dumps(row))
            if row["status"] != "ok":
                raise ValueError(case)
