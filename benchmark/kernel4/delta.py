"""Check or reproduce the small sharp-output experiment separately."""

import argparse
import json
import sys
from pathlib import Path
from statistics import median

from report import AXIOMS, PUBLISHED, measurements, read, read_case, require
from study import BASE, HERE, command

ORDERS = (4, 8, 16)
MODES = ("direct", "delta", "adaptive")


def collect(root):
    return {
        "baseline": BASE,
        "cases": {
            f"{method}-{n}": read_case(root / "study" / f"{method}-{n}")
            for n in ORDERS
            for method in MODES
        },
    }


def check(data):
    require(data["baseline"] == BASE, "wrong revision")
    for n in ORDERS:
        claims = set()
        for method in MODES:
            name = f"{method}-{n}"
            rec = data["cases"][name]
            g = rec["producer"]
            claims.add(g["claim"])
            require(len(rec["runs"]) == 2 and len(g["generation_s"]) == 3, name)
            for i, t in enumerate(rec["runs"], 1):
                require(
                    t["trial"] == i
                    and t["source"] == rec["source"]
                    and t["source_B"] == rec["bytes"]
                    and t["seconds"] == 28
                    and t["MiB"] == 3300,
                    name,
                )
                for stage in ("build", "replay"):
                    v = t[stage]
                    if v["status"] != "ok":
                        require(
                            (v["status"] == "rss" and v["peak_KiB"] >= 3300 * 1024)
                            or (v["status"] == "timeout" and v["wall_s"] >= 28),
                            name,
                        )
                        break
                    if stage == "build":
                        require(
                            t["axioms"] == AXIOMS and t["claims"] == ["Study"], name
                        )
            values = measurements(rec)
            print(
                name,
                [
                    round(median(values[k]), 4)
                    for k in ("type checking", "build", "replay")
                ]
                if values
                else [r.get("replay", r["build"])["status"] for r in rec["runs"]],
            )
        require(len(claims) == 1, "different numerical claims")


def experiment(root):
    root.mkdir(parents=True)
    base = root / "base"
    base.mkdir()
    archive = root / "base.tar"
    command("git", "archive", "-o", archive, BASE)
    command("tar", "xf", archive, "-C", base)
    for mode, project, methods in [
        ("new", ".", MODES[:2]),
        ("old", str(base), MODES[2:]),
    ]:
        command("julia", "--project=" + project, HERE / "delta.jl", root, mode, *ORDERS)
        command(
            sys.executable,
            HERE.parent / "kernel3/run.py",
            root,
            *(f"{m}-{n}" for n in ORDERS for m in methods),
            "--trials",
            2,
            "--timeout",
            28,
            "--memory",
            3300,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path, nargs="?")
    parser.add_argument("--collect", action="store_true")
    args = parser.parse_args()
    if args.root:
        root = args.root.resolve()
        if not args.collect:
            experiment(root)
        data = collect(root)
        check(data)
        (root / "delta.json").write_text(json.dumps(data, indent=2) + "\n")
    else:
        check(read(PUBLISHED / "delta.json"))
