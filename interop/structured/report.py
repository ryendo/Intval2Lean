"""Tabulate independent repetitions. Ratios use the unrounded time medians."""

import csv
import sys
from fractions import Fraction
from pathlib import Path
from statistics import median


def rows(path):
    with path.open() as source:
        return list(csv.DictReader(source))


def summary(values, scale=1):
    xs = [scale * x for x in values]
    return f"{median(xs):.2f} [{min(xs):.2f}, {max(xs):.2f}]"


def table(head, data):
    print("| " + " | ".join(head) + " |")
    print("|" + "---|" * len(head))
    for row in data:
        print("| " + " | ".join(map(str, row)) + " |")
    print()


def repeat(folder, name):
    runs = [rows(folder / f"run{i}/fastdata/{name}.csv") for i in (1, 2, 3)]
    for group in zip(*runs, strict=True):
        if len({(r.get("case", r.get("problem")), r["N"], r.get("method")) for r in group}) != 1:
            raise ValueError("mismatched repetitions")
        yield group


def compare(folder, name, a, b):
    for group in repeat(folder, name):
        x, y = [[float(row[k]) for row in group] for k in (a, b)]
        yield (
            group[0]["case"],
            summary(x, 1000),
            summary(y, 1000),
            f"{median(x) / median(y):.2f}×",
            max(int(r.get("max_iter", 0)) for r in group)
            if "max_iter" in group[0] and group[0]["method"] != "fixed"
            else "–",
        )


def numerics(folder):
    table(
        ["Linear system", "Direct (ms)", "Selected (ms)", "Ratio", "Max. CG steps"],
        compare(folder, "selected", "direct", "shared"),
    )
    table(
        ["Triangle", "Endpoint LDLᵀ (ms)", "Shared cut (ms)", "Ratio"],
        [row[:-1] for row in compare(folder, "eig36", "old_sec", "mean_sec")],
    )
    table(
        ["Operator", "Preconditioner", "Time (ms)", "Steps", "Factor nnz"],
        [
            (
                g[0]["problem"],
                g[0]["method"],
                summary([float(r["total"]) for r in g], 1000),
                max(int(r["it"]) for r in g),
                g[0]["nnz"],
            )
            for g in repeat(folder, "precond")
        ],
    )
    table(
        ["Triangle", "CG", "PCG", "Reordered PCG", "Condition bound", "Reordered bound"],
        [
            (
                r["case"],
                r["plain"],
                r["pcg"],
                r["best"],
                f"{float(r['initial_bound']):.2f}",
                f"{float(r['best_bound']):.2f}",
            )
            for r in rows(folder / "data/iterations.csv")
        ],
    )
    table(
        ["Triangle", "Level", "Uniform width", "Height width", "Ratio"],
        [
            (
                r["shape"],
                r["j"],
                *(f"{float(r[f'{k}_U']) - float(r[f'{k}_L']):.4f}" for k in ("uniform", "height")),
                f"{float(r['uniform_width_over_height_width']):.2f}×",
            )
            for r in rows(folder / "data/comparison.csv")
            if r["free_nodes"] == "1225"
        ],
    )
    table(
        ["κ", "σ", "Raw bound", "Corrected bound", "Ratio"],
        [
            (
                r["k"],
                r["s"],
                f"{float(r['naive']):.5g}",
                f"{float(r['norm_hi']):.5g}",
                f"{float(r['naive']) / float(r['norm_hi']):.2f}×",
            )
            for r in rows(folder / "fastdata/algebraic.csv")
        ],
    )
    for r in rows(folder / "fastdata/graph.csv"):
        if r["trees"] == "16":
            first = float(r["first"])
            corrected = float(Fraction(r["corrected_hi"]))
            print(
                f"Graph {r['N']} / {r['edges']}  {first:.6g}  {float(r['mixed']):.6g}  {corrected:.6g}  {first / corrected:.2f}×"
            )
    r = rows(folder / "fastdata/heat.csv")[-1]
    print("Heat", r["N"], r["step"], r["upper_accumulated"], r["observed"])
    for r in rows(folder / "fastdata/compliance.csv"):
        print("Extrema", r["N"], r["choices_power_2"], r["min_rel_gap"], r["max_rel_gap"])


def kernel(folder):
    samples = rows(folder / "timings.csv")
    for name in dict.fromkeys(s["case"] for s in samples):
        group = [s for s in samples if s["case"] == name]
        if [s["trial"] for s in group] != ["1", "2", "3"]:
            raise ValueError("incomplete trial group")

        def values(k):
            return [float(s[k]) for s in group]

        print(
            name,
            group[0]["source_bytes"],
            *(
                f"{median(values(k + '_s')) * 1000:.2f}"
                for k in ("import", "parsing", "elaboration", "checking", "build", "replay")
            ),
            *(round(max(values(k + "_KiB")) / 1024) for k in ("build", "replay")),
        )
        combined = [x + y for x, y in zip(values("build_s"), values("replay_s"), strict=True)]
        print("Build + replay (ms)", summary(combined, 1000))
        print(
            "Ranges (ms)",
            *(summary(values(k + "_s"), 1000) for k in ("checking", "build", "replay")),
        )


if __name__ == "__main__":
    numerics(Path(sys.argv[1]))
    for folder in sys.argv[2:]:
        kernel(Path(folder))
