"""Reproduce and check the reduction experiments. No Lean timings in this file."""

import argparse
import hashlib
import json
import platform
import random
import resource
from pathlib import Path
from statistics import median
from time import perf_counter

import reduction as r

PUBLISHED = Path(__file__).resolve().parents[1] / "results/sign_product/trials.json"
ORDERS = (8, 16, 32, 64, 128, 256)
COSTS = ("produce", "write", "read", "prepare", "encode", "zero")


def dump(x):
    return json.dumps(x, separators=(",", ":")).encode()


def fixture(n, mode):
    rng = random.Random(n)
    a = [[rng.choice((-1, 1)) for _ in range(n)] for _ in range(n)]
    b = [[rng.choice((-1, 1)) for _ in range(n)] for _ in range(n)]
    if mode == "coherent":
        a = [[1] * n for _ in range(n)]
        b = [[1] * n for _ in range(n)]
    return a, b, r.mm(a, b)


def measure(n, mode):
    a, b, c = fixture(n, mode)
    inputs = hashlib.sha256(dump([a, b, c])).hexdigest()
    out = []
    for seed in range(3):
        trial = {"seed": seed}
        t = perf_counter()
        w = r.produce(a, b, seed=seed)
        trial["produce"] = perf_counter() - t
        t = perf_counter()
        wire = dump(w)
        trial["write"] = perf_counter() - t
        t = perf_counter()
        decoded = json.loads(wire)
        trial["read"] = perf_counter() - t
        trial["bytes"] = len(wire)
        trial["witness"] = hashlib.sha256(wire).hexdigest()
        t = perf_counter()
        pending = r.prepare(a, b, c, decoded)
        trial["prepare"] = perf_counter() - t
        widths = []
        packing = checking = 0.0
        for case in pending:
            t = perf_counter()
            left, right, d = r.encode(case)
            packing += perf_counter() - t
            t = perf_counter()
            r.require(r.orthogonal(left, right, d), "failed sign product")
            checking += perf_counter() - t
            widths.append(d)
        trial.update(
            encode=packing,
            zero=checking,
            widths=widths,
            bit_pairs=n * n * sum(widths),
            cumulative_peak_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        )
        out.append(trial)
    return {"inputs": inputs, "runs": out}


def check(data):
    for n in ORDERS:
        count, _, cap = r.settings(n)
        for mode in ("sign", "coherent"):
            rec = data["cases"][f"{mode}-{n}"]
            a, b, c = fixture(n, mode)
            r.require(
                hashlib.sha256(dump([a, b, c])).hexdigest() == rec["inputs"],
                "different inputs",
            )
            runs = rec["runs"]
            r.require(len(runs) == 3, "trial count")
            for t, s in enumerate(runs):
                r.require(
                    s["seed"] == t and s["bytes"] > 0 and all(s[k] > 0 for k in COSTS),
                    "record",
                )
                widths = s["widths"]
                r.require(
                    0 < len(widths) <= count
                    and all(0 < d <= 4 * cap * (count + 1) * n for d in widths),
                    "width",
                )
                r.require(s["bit_pairs"] == n * n * sum(widths), "work")
            print(
                n,
                mode,
                *(f"{median(s[k] for s in runs):.5g}" for k in COSTS),
                median(s["bit_pairs"] for s in runs),
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--run", type=Path)
    args = parser.parse_args()
    if args.run:
        r.require(not args.run.exists(), "supply a fresh path")
        data = {
            "python": platform.python_version(),
            "system": platform.system(),
            "cpu": next(
                s.split(":", 1)[1].strip()
                for s in Path("/proc/cpuinfo").read_text().splitlines()
                if s.startswith("model name")
            ),
            "cases": {},
        }
        for n in ORDERS:
            for mode in ("sign", "coherent"):
                data["cases"][f"{mode}-{n}"] = measure(n, mode)
                print("done", n, mode, flush=True)
        check(data)
        args.run.write_text(json.dumps(data, indent=2) + "\n")
    else:
        check(json.loads(PUBLISHED.read_text()))
