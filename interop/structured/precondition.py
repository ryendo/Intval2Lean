# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Common factor alternatives. Same matrix action and right-hand sides in each timed solve."""

if not __debug__:
    raise RuntimeError("assertions must be enabled")

from math import sqrt
from statistics import median
from time import perf_counter as now

import numpy as np
from design import Grid
from p1 import EXAMPLES
from scipy import sparse as sp
from scipy.sparse import linalg as sla
from shared import Family
from solve_bench import factor, masks, write


def run(n=96, count=12, repeats=3):
    g = Grid(EXAMPLES["obtuse"], n, True)
    f = Family(g)
    rng = np.random.default_rng(725)
    pat = masks(f, rng, count)
    rhs = [rng.standard_normal(f.n) for _ in pat]
    diag = sp.diags(2 * f.M.diagonal())
    for tag, k, s in [("reaction", 1, 15), ("heat", 1 / 200, 1), ("strong reaction", 1, 1000)]:
        A = (k * f.K + s * f.M).tocsc()
        for method in ["K", "five", "average"]:
            times = []
            setup = []
            for rep in range(repeats):
                T = now()
                P = {
                    "K": lambda: k * f.K,
                    "average": lambda: A,
                    "five": lambda: k * f.K + s * diag,
                }[method]()
                L = factor(P)
                B = sla.LinearOperator(P.shape, matvec=L.solve, dtype=float)
                setup.append(now() - T)
                it = []
                errs = []
                for m, b in zip(pat, rhs):
                    z = s * f.delta(m)

                    def mv(v):
                        return A @ v + f.Bt @ (z * (f.B @ v))

                    H = sla.LinearOperator(P.shape, matvec=mv, dtype=float)
                    a = []
                    y, info = sla.cg(H, b, rtol=1e-10, M=B, callback=lambda u: a.append(1))
                    rel = np.linalg.norm(mv(y) - b) / np.linalg.norm(b)
                    assert info == 0 and rel < 2e-10
                    it.append(len(a))
                    errs.append(rel)
                times.append(now() - T)
            d = sqrt(float(f.delta2(k, s)))
            q = (
                max(float(g.T.b), float(g.T.a), 1 - float(g.T.a)) ** 2
                * float(g.scale)
                / n**2
                * s
                / (4 * k)
            )
            yield dict(
                problem=tag,
                method=method,
                N=f.n,
                nnz=L.nnz,
                setup=median(setup),
                total=median(times),
                it=max(it),
                res=max(errs),
                bound=None
                if method == "K"
                else (1 + d) / (1 - d) * (1 + q if method == "five" else 1),
            )


if __name__ == "__main__":
    write(run(), "precond")
