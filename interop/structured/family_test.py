# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
from fractions import Fraction as Q
from math import sqrt
from time import perf_counter

import numpy as np
from design import Grid
from p1 import EXAMPLES
from shared import Family, combine, error_bound, mv
from solve_bench import write


def certs(n=36):
    f = Family(Grid(EXAMPLES["obtuse"], n, True))
    rng = np.random.default_rng(147)
    m = rng.integers(0, 2, f.q, dtype=np.int8)
    F = rng.integers(-100, 101, f.n).tolist()
    for k, s in [(1, 0), (1, 15), (Q(1, 200), 1), (0, 1)]:
        r = f.solver(k, s)
        z, it, err = r.solve(m, np.asarray(F, float), rtol=1e-6)
        h = 2**56
        X = [round(t * h) for t in z]
        Y = [h * t for t in F]
        U, d, M = combine(f, m, k, s)
        R = [d * y - x for y, x in zip(Y, mv(U, X))]
        # Solve for an independent correction. Only its integer coefficients are used.
        v, _, _ = r.solve(m, np.asarray(R, float) / d, rtol=1e-7)
        t0 = perf_counter()
        b = error_bound(f, m, k, s, Y, X, h, [round(t) for t in v])
        dt = perf_counter() - t0
        yield dict(
            N=f.n,
            k=k,
            s=s,
            iterations=it,
            rel_res=err,
            naive=sqrt(float(b["raw"])),
            norm_lo=sqrt(float(b["lo"])),
            norm_hi=sqrt(float(b["hi"])),
            rel_width_sq=float((b["hi"] - b["lo"]) / b["lo"]),
            check_sec=dt,
            **{i: str(v) for i, v in b.items() if i != "channels"},
        )


if __name__ == "__main__":
    write(certs(), "algebraic")
