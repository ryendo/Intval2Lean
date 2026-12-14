"""Linux. Run from the repository root after lake build. See docs/product-benchmarks.md."""

import argparse
import csv
import datetime
import json
import os
import platform
import re
import shutil
import statistics
import subprocess
import tomllib
from hashlib import sha256
from pathlib import Path

from proofs import HERE, check, comparison, direct, endpoints, readback

ORDERS = (2, 3, 4, 8, 16, 32, 64, 128)
REPS = 9
FLAGS = ["-std=c++17", "-O2", "-frounding-math", "-ffp-contract=off"]


def output(*cmd):
    return subprocess.check_output(cmd, text=True).strip()


def git(path, *args):
    return output("git", "-C", path, *args)


def environment():
    cpu = re.search(r"^model name\s*: (.+)", Path("/proc/cpuinfo").read_text(), re.MULTILINE)[1]
    mem = int(Path("/proc/meminfo").read_text().split()[1])
    env = {
        "cpu": cpu,
        "affinity": sorted(os.sched_getaffinity(0)),
        "workers": 1,
        "ram_KiB": mem,
        "os": platform.freedesktop_os_release()["PRETTY_NAME"],
        "kernel": platform.release(),
        "lean": output("lake", "env", "lean", "--version"),
        "intval2lean": git(".", "rev-parse", "HEAD"),
        "date_utc": str(datetime.datetime.now(datetime.UTC).date()),
    }
    if git(
        ".",
        "status",
        "--porcelain",
        "--",
        "src",
        "ext",
        "Intval2Lean",
        "Intval2Lean.lean",
        "*.toml",
        "lake-manifest.json",
        "lean-toolchain",
        "benchmark/dense_product.jl",
        "benchmark/dense_replay.py",
        "benchmark/explicit_dense.jl",
    ):
        raise ValueError("Use clean package sources")
    for p in json.loads(Path("lake-manifest.json").read_text())["packages"]:
        if p["name"] in ("mathlib", "LeanCert"):
            directory = Path(".lake/packages") / p["name"]
            rev = git(directory, "rev-parse", "HEAD")
            if rev != p["rev"] or git(directory, "diff", "--name-only", "HEAD", "--", "*.lean"):
                raise ValueError(f"unexpected dependency {directory}")
            env[p["name"]] = rev
    return env


def numerical(root, env):
    def julia(action):
        subprocess.run(
            [
                "julia",
                "--project=benchmark",
                HERE / "inputs.jl",
                action,
                root,
                str(REPS),
                *map(str, ORDERS),
            ],
            check=True,
            timeout=300,
        )

    julia("sample")
    env.update(tomllib.loads((root / "julia.toml").read_text()))
    kv = os.getenv("KV_ROOT")
    cxx = os.getenv("CXX", "g++")
    if not kv or not shutil.which(cxx):
        env["kv_skip"] = "KV_ROOT unset" if not kv else f"{cxx} unavailable"
    else:
        if git(kv, "status", "--porcelain", "--", "kv"):
            raise ValueError("Use clean kv headers")
        env.update(
            kv=git(kv, "rev-parse", "HEAD"),
            kv_release=git(kv, "describe", "--tags", "--always"),
            compiler=output(cxx, "--version").splitlines()[0],
            flags=FLAGS,
        )
        extra = ["-I" + os.environ["BOOST_ROOT"]] if "BOOST_ROOT" in os.environ else []
        subprocess.run([cxx, *FLAGS, "-I" + kv, *extra, HERE / "kv.cpp", "-o", root / "kv"], check=True)
        for n in ORDERS:
            v = int(output(root / "kv", root / str(n), str(n), str(REPS)))
            env["boost"] = f"{v // 100000}.{v // 100 % 1000}.{v % 100}"
    julia("emit")


def measure(d, n):
    def digest(k):
        return sha256((d / k).read_bytes()).hexdigest()

    def widths(k):
        return [h - l for l, h in endpoints(d / k, n)]

    total = sum(widths("ia"))
    row = {"n": n, "A": digest("A"), "B": digest("B"), "outputs": {}}
    for key in ("ia", "kv", "dot"):
        if not (d / key).exists():
            continue
        w = widths(key)
        result = {
            "sha256": digest(key),
            "identical_ia": digest(key) == digest("ia"),
            "max_width": float(max(w)),
            "width_ratio": float(sum(w) / total),
        }
        if key != "dot":
            t = list(map(float, (d / (key + ".times")).read_text().split()))
            if len(t) != REPS or not all(0 < x < 600 for x in t):
                raise ValueError("bad measurements")
            result.update(samples_s=t, median_s=statistics.median(t))
        row["outputs"][key] = result
    return row


def formula_rows(directory):
    with (directory / "measurements.tsv").open() as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    if [r["n"] for r in rows] != ["1024", "10000"]:
        raise ValueError("incomplete formula series")
    for row in rows:
        if (row["method"], row["regime"], row["status"]) != ("midpoint", "medium", "ok"):
            raise ValueError(row)
        case = directory / ("midpoint-medium-" + row["n"])
        count = len(list((case / "certificate").glob("*.lean")))
        audit = (case / f"lean-{count - 1}.log").read_text()
        if "Case_Dense.result' depends on axioms: [propext, Classical.choice, Quot.sound]" not in audit:
            raise ValueError("missing axiom audit")
        row["modules"] = count
        bundle = case / "certificate"
        row["source_B"] = sum(f.stat().st_size for f in bundle.glob("*.lean"))
        row["payload_B"] = sum(f.stat().st_size for f in bundle.glob("*.a7"))
        row["payloads_sha256"] = (bundle / "payloads.sha256").read_text().strip()
        row["olean_B"] = sum(f.stat().st_size for f in case.glob("*.olean"))
        row["scalar_witnesses"] = 0
        if sum(f.stat().st_size for f in bundle.iterdir()) != int(row["bytes"]):
            raise ValueError("bundle size mismatch")
        row["axioms"] = audit.split("depends on axioms: ")[1].splitlines()[0]
        for tag, key in (("lean", "lean_s"), ("kernel", "replay_s")):
            raw = [float((case / f"{tag}-{i}.time").read_text().split()[0]) for i in range(count)]
            if round(sum(raw), 2) != float(row[key]):
                raise ValueError("stage sum mismatch")
            row[tag + "_samples_s"] = raw
    return rows


def run(root, formula):
    root.mkdir(parents=True)
    env = environment()
    numerical(root, env)
    results = {
        "environment": env,
        "numerical": [measure(root / str(n), n) for n in ORDERS],
        "proofs": [],
        "audits": [],
        "formula": formula_rows(formula) if formula else [],
    }

    def save():
        (root / "results.json").write_text(json.dumps(results, indent=2, allow_nan=False) + "\n")

    save()
    for n in (8, 2, 3, 4, 64, 128):
        d = root / str(n)
        for key in ("dot", "ia", "kv"):
            name = key.capitalize() + "Packed"
            if not (d / (name + ".lean")).exists():
                continue
            modules = [name]
            if key == "dot":
                direct(d, n, "Direct")
                modules = ["Direct", "DotDense", name]
                direct(d, n, "Norm")
                modules.append("Norm")
            ok = []
            for m in modules:
                print(n, m, flush=True)
                row = check(d, m, n, 60 if m == "Norm" else 360)
                if m.endswith("Packed"):
                    row["endpoints_compared"] = readback(d, m, key, n)
                results["proofs"].append(dict(row, output=key))
                save()
                if row["status"] == "ok":
                    ok.append(m)
            if n <= 8:
                comparison(d, n, key, ok)
                row = check(d, "Compare", n, 240)
                results["audits"].append(dict(row, output=key, checked=ok))
                for p in d.glob("Compare*"):
                    p.rename(p.with_name(key + "_" + p.name))
                save()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path)
    cli.add_argument("--formula", type=Path, help="completed midpoint dense_replay.py directory")
    cli.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    args = cli.parse_args()
    os.sched_setaffinity(0, {args.cpu})
    os.environ.update(
        LEAN_NUM_THREADS="1",
        JULIA_NUM_THREADS="1",
        OPENBLAS_NUM_THREADS="1",
        OMP_NUM_THREADS="1",
        JULIA_LOAD_PATH="@:@stdlib",
    )
    run(args.directory.resolve(), args.formula)
