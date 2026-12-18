# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Variable-step backward Euler on a fixed conforming space.
Algebraic trajectory enclosure relative to the exact time-discrete solution."""

if not __debug__:
    raise RuntimeError("assertions must be enabled")

from fractions import Fraction as Q
from math import isqrt

import numpy as np
from design import Grid
from p1 import EXAMPLES
from scipy.sparse import linalg as sla
from shared import Family, chain_gap, combine, error_bound, mv
from solve_bench import write


def ceil_root(q, p=10**26):
    if q < 0:
        raise ArithmeticError("negative norm")
    if not q:
        return Q(0)
    return Q(1 + isqrt(q.numerator * p * p // q.denominator), p)


def ceiling(q, p=10**26):
    return Q(-(-q.numerator * p // q.denominator), p)


def evolve(n=24, steps=18):
    f = Family(Grid(EXAMPLES["obtuse"], n, True))
    mask = np.random.default_rng(23).integers(0, 2, f.q, dtype=np.int8)
    K, M = f.exact(mask)
    A, B = f.K, f.matrix(mask)
    gamma = chain_gap(f, M)
    dt = Q(1, 2000)
    solver = f.solver(dt, 1)
    # Known, exactly represented initial nodal values.
    scale = 2**45
    g = f.g

    def hat(x, y):
        t = Q(y, n * g.B)
        s = Q(x, n * g.D) - g.T.a * t
        return 27 * t * s * (1 - t - s)

    X = [round(scale * hat(x, y)) for x, y in g.pts]
    reference = np.asarray(X, dtype=float) / scale
    E = Q(0)
    T = Q(0)
    if n <= 6:
        from flint import fmpq_mat

        def mat(A):
            return fmpq_mat(
                [[A.get((min(i, j), max(i, j)), 0) for j in range(f.n)] for i in range(f.n)]
            )

        bm = mat(M)
        exact = fmpq_mat([[a] for a in X])
    for j in range(1, steps + 1):
        h = dt * Q(10 + (7 * j) % 5 - 2, 10)
        T += h
        rhs = mv(M, X)
        y, it, _ = solver.solve(mask, np.asarray(rhs, float) / (f.unit * scale), rtol=1e-7, shift=h)
        Y = [round(t * scale) for t in y]
        # F=rhs/(unit*scale); new iterate Y/scale. All trial and load inputs are integers.
        J = f.unit * scale
        target = [t * f.unit for t in Y]
        op, mul, _ = combine(f, mask, h, 1)
        R = [mul * a - b for a, b in zip(rhs, mv(op, target))]
        v, _, _ = solver.solve(mask, np.array(R, float) / mul, rtol=1e-7, shift=h)
        b = error_bound(f, mask, h, 1, rhs, target, J, [round(t) for t in v])
        factor = 1 / (1 + h * gamma)
        local = ceil_root(b["hi"] * factor)
        E = ceiling(E * factor + local)
        if n <= 6:
            exact = mat(op).solve(bm * exact * (mul // f.unit))
            diff = exact - fmpq_mat([[a] for a in Y])
            true2 = Q(str((diff.transpose() * bm * diff)[0, 0])) / (f.unit * scale**2)
            if not true2 <= E * E:
                raise ArithmeticError("failed exact trajectory check")
        X = Y
        # Floating direct solve for comparison only.
        reference = sla.spsolve(B + float(h) * A, B @ reference)
        delta = np.asarray(X, float) / scale - reference
        observed = np.sqrt(delta @ (B @ delta))
        assert observed <= float(E) + 1e-14
        yield dict(
            step=j,
            N=g.N,
            time=str(T),
            dt=str(h),
            iters=it,
            gap_lower=float(gamma),
            damping=float(factor),
            upper_local=float(local),
            upper_accumulated=float(E),
            observed=observed,
            exact_upper=str(E),
            exact_local=str(local),
            exact_gap=str(gamma),
        )


if __name__ == "__main__":
    write(evolve(), "heat")
