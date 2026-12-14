"""Rerun both numerical libraries and compare to the immutable baseline files."""

import json
import os
import subprocess
import sys
import tomllib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "product"))
from run import FLAGS, HERE, REPS, git, measure, output

orders = (8, 16, 32, 64, 128)
root = Path(sys.argv[1]).resolve()
out = root / "numerical"
out.mkdir()
subprocess.run(
    [
        "julia",
        "--project=benchmark",
        HERE / "inputs.jl",
        "sample",
        out,
        str(REPS),
        *map(str, orders),
    ],
    check=True,
)
meta = tomllib.loads((out / "julia.toml").read_text())
kv = os.environ["KV_ROOT"]
cxx = os.getenv("CXX", "g++")
if git(kv, "status", "--porcelain", "--", "kv"):
    raise ValueError("kv source changes")
extra = ["-I" + os.environ["BOOST_ROOT"]] if "BOOST_ROOT" in os.environ else []
subprocess.run(
    [cxx, *FLAGS, "-I" + kv, *extra, HERE / "kv.cpp", "-o", out / "kv"], check=True
)
meta.update(
    kv=git(kv, "rev-parse", "HEAD"),
    kv_release=git(kv, "describe", "--tags", "--always"),
    compiler=output(cxx, "--version").splitlines()[0],
    flags=FLAGS,
    cpu=sorted(os.sched_getaffinity(0)),
)
rows = []
for n in orders:
    case = out / str(n)
    for key in ["A", "B", "ia"] + (["dot"] if n == 8 else []):
        if (root / "data" / str(n) / key).read_bytes() != (case / key).read_bytes():
            raise ValueError((case, key))
    v = int(output(out / "kv", case, str(n), str(REPS)))
    meta["boost"] = f"{v // 100000}.{v // 100 % 1000}.{v % 100}"
    rows.append(measure(case, n))
(out / "sample.json").write_text(
    json.dumps({"environment": meta, "rows": rows}, indent=2) + "\n"
)
