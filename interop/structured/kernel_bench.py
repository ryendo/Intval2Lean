"""Build and independently replay small concrete certificates. Run under lake env on Linux."""

import argparse
import csv
import os
import re
import subprocess
import time
from pathlib import Path

from generate import generate
from graph_ls import Graph
from p1 import EXAMPLES

ROOT = Path(__file__).resolve().parents[2]


def profile(log, key):
    match = re.search(r"^\s*" + re.escape(key) + r" ([\d.]+)(ms|s|μs)$", log, re.M)
    if not match:
        raise ValueError(f"missing Lean profile counter {key}")
    return float(match[1]) * {"s": 1, "ms": 1e-3, "μs": 1e-6}[match[2]]


def timed(folder, tag, cmd):
    rss = folder / (tag + ".rss")
    log = folder / (tag + ".log")
    with log.open("x") as output:
        start = time.monotonic()
        subprocess.run(
            ["/usr/bin/time", "-f", "%M", "-o", rss, *cmd],
            cwd=folder,
            env={**os.environ, "LEAN_PATH": str(folder) + os.pathsep + os.environ["LEAN_PATH"]},
            check=True,
            stdout=output,
            stderr=subprocess.STDOUT,
        )
        wall = time.monotonic() - start
    return wall, int(rss.read_text()), log.read_text()


def prepare(folder):
    g = Graph(2, [(0, 1, 2), (1, 2, 3), (2, 0, 1)])
    g.add_tree([2, 0, 1])
    g.write_witness(folder / "flow.toml", [1, 2, -1], [1, 2], 3, [1, 0])
    # Re-enter the actual problem independently of the untrusted witness.
    subprocess.run(
        [
            "julia",
            "--startup-file=no",
            f"--project={ROOT}",
            "-e",
            """
        using Intval2Lean
        w = graph_witness("flow.toml")
        p = graph_least_squares_proof([(1,2,2),(2,3,3),(3,1,1)],
            [1,2,-1], [1//3,2//3,0]; w...)
        write_lean("Flow.lean",p;audit=true)
    """,
        ],
        cwd=folder,
        check=True,
    )
    for name, lumped in [("Consistent", False), ("Lumped", True)]:
        (folder / (name + ".lean")).write_text(generate(EXAMPLES["obtuse"], 4, lumped=lumped))


def run(folder, heat):
    folder.mkdir()
    if heat:
        import generate_heat
        from heat import evolve

        (folder / "Heat.lean").write_text(generate_heat.generate(evolve()))
        names = ["Heat"]
    else:
        prepare(folder)
        names = ["Flow", "Consistent", "Lumped"]
    with (folder / "timings.csv").open("x") as output:
        writer = None
        for trial in range(1, 4):
            for name in names:
                src = name + ".lean"
                obj = name + ".olean"
                tag = f"{name}{trial}"
                wall, rss, log = timed(
                    folder,
                    tag,
                    [
                        "lean",
                        "--profile",
                        "-Dprofiler.threshold=999999",
                        "-DwarningAsError=true",
                        "-o",
                        obj,
                        src,
                    ],
                )
                replay, replay_rss, _ = timed(folder, tag + "Replay", ["leanchecker", name])
                row = dict(
                    trial=trial,
                    case=name,
                    source_bytes=(folder / src).stat().st_size,
                    olean_bytes=(folder / obj).stat().st_size,
                    build_s=wall,
                    import_s=profile(log, "import"),
                    parsing_s=profile(log, "parsing"),
                    elaboration_s=profile(log, "elaboration"),
                    checking_s=profile(log, "type checking"),
                    build_KiB=rss,
                    replay_s=replay,
                    replay_KiB=replay_rss,
                )
                if writer is None:
                    writer = csv.DictWriter(output, fieldnames=list(row))
                    writer.writeheader()
                writer.writerow(row)
                output.flush()
                print(name, trial, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--heat", action="store_true")
    args = parser.parse_args()
    run(args.output.resolve(), args.heat)
