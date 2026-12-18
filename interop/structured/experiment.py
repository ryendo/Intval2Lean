# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Reproduce the full-space inertia and convergence tables one mesh at a time."""

import csv
import json
import sys
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal, localcontext
from fractions import Fraction as Q
from pathlib import Path
from time import perf_counter

from inertia import certify
from p1 import EXAMPLES, direct, local, matrices


def fmt(v, direction):
    with localcontext() as ctx:
        ctx.prec = 20
        ctx.rounding = direction
        return str(Decimal(v.numerator) / Decimal(v.denominator))


def run(name, grid=(4, 6, 8, 16, 32, 64, 128)):
    T = EXAMPLES[name]
    ref = Path("data/ref_" + name + ".json")
    reference = (
        [[Q(y) for y in row] for row in json.loads(ref.read_text())] if ref.exists() else None
    )
    rows = []
    for n in grid:
        vals, X = direct(T, n)
        lump = direct(T, n, lumped=True)[0]
        K, M = matrices(T, n)
        N = K.shape[0]
        if n <= 16:
            directK, directM = local(T, n)
            assert abs(K - directK).max() < 2e-13 and abs(M - directM).max() < 1e-14
        t0 = perf_counter()
        brackets = certify(T, n, vals, 10)
        elapsed = perf_counter() - t0
        for j, lo, hi, S, il, iu, bits, fill, updates, front in brackets:
            l, u = Q(lo, S), Q(hi, S)
            assert il == j - 1 and iu == j and 0 < l < u
            if reference:
                a, b = reference[j - 1]
                assert 0 < a < b < l
            prior = next((z for z in rows if z["n"] == n // 2 and z["j"] == j), None)
            p1 = p2 = ""
            if prior and reference:
                coarse_l = Q(prior["L"], prior["S"])
                coarse_u = Q(prior["U"], prior["S"])
                assert coarse_l > u
                # (coarse−lambda)/(fine−lambda) increases with lambda for disjoint enclosures.
                p1 = fmt((coarse_l - a) / (u - a), ROUND_FLOOR)
                p2 = fmt((coarse_u - b) / (l - b), ROUND_CEILING)
            rows.append(
                dict(
                    shape=name,
                    n=n,
                    N=N,
                    j=j,
                    L=lo,
                    U=hi,
                    S=S,
                    negativeL=il,
                    negativeU=iu,
                    precision=bits,
                    nnz_K=K.nnz,
                    nnz_M=M.nnz,
                    ldl_entries=fill,
                    updates=updates,
                    front=front,
                    eigenvalue=f"{vals[j - 1]:.12f}",
                    lumped_double=f"{lump[j - 1]:.12f}",
                    gap_lo=fmt(l - b, ROUND_FLOOR) if reference else "",
                    gap_hi=fmt(u - a, ROUND_CEILING) if reference else "",
                    relative_lo=fmt((l - b) / b, ROUND_FLOOR) if reference else "",
                    relative_hi=fmt((u - a) / a, ROUND_CEILING) if reference else "",
                    ratio_lo=p1,
                    ratio_hi=p2,
                )
            )
        print(
            name,
            n,
            N,
            vals,
            "bits",
            bits,
            "updates",
            updates,
            "ldl seconds",
            round(elapsed, 3),
            flush=True,
        )
        with open(f"data/{name}.csv", "w") as stream:
            w = csv.DictWriter(stream, fieldnames=list(rows[0]))
            w.writeheader()
            w.writerows(rows)
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("do not disable assertions")
    run(sys.argv[1])
