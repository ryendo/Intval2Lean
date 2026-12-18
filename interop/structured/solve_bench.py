# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
if not __debug__:
    raise RuntimeError("assertions must be enabled")

import csv
import sys
from fractions import Fraction as Q
from math import sqrt
from statistics import median
from time import perf_counter as clock

import numpy as np
from design import Grid
from p1 import EXAMPLES
from scipy.sparse import linalg as sla
from shared import Family, Select


def masks(f, rng, count):
    return [rng.integers(0, 2, f.q, dtype=np.int8) for _ in range(count)]


def factor(A):
    return sla.splu(A.tocsc(), permc_spec="COLAMD", diag_pivot_thresh=0.0)


def run(size, steps, repeat):
    rng = np.random.default_rng(725)
    g = Grid(EXAMPLES["obtuse"], size, True)
    f = Family(g)
    pat = masks(f, rng, steps)
    rhs = [rng.standard_normal(f.n) for _ in pat]
    for name, k, s in [
        ("reaction", 1, 15),
        ("heat", Q(1, 200), 1),
        ("mass", 0, 1),
        ("poisson", 1, 0),
    ]:
        t1 = []
        t2 = []
        t3 = []
        t4 = []
        for rep in range(repeat):
            T = clock()
            # In the Poisson case, reuse the factor in both methods.
            solutions = []
            if s == 0:
                P = factor(f.K)
                solutions = [P.solve(b) for b in rhs]
            else:
                for mask, b in zip(pat, rhs):
                    A = float(k) * f.K + float(s) * f.matrix(mask)
                    solutions.append(factor(A).solve(b))
            t1.append(clock() - T)
            T = clock()
            common = Select(f, k, s)
            Y = [common.solve(mask, b, rtol=1e-10) for mask, b in zip(pat, rhs)]
            t2.append(clock() - T)
            err = max(
                np.linalg.norm(x - y) / np.linalg.norm(x) for x, (y, it, rel) in zip(solutions, Y)
            )
            # Compare actual residual against full independent sparse matvec.
            res = max(
                np.linalg.norm(float(k) * (f.K @ y) + float(s) * (f.matrix(m) @ y) - b)
                / np.linalg.norm(b)
                for (y, it, _), m, b in zip(Y, pat, rhs)
            )
            assert res < 3e-10 and err < 1e-7
            # Timings for only the baselines' factorizations and solves (excludes mass assembly).
            if s:
                w = 0.0
                for mask, b in zip(pat, rhs):
                    A = float(k) * f.K + float(s) * f.matrix(mask)
                    T = clock()
                    factor(A).solve(b)
                    w += clock() - T
                t3.append(w)
            else:
                t3.append(t1[-1])
            if s:
                T = clock()
                for m, b in zip(pat, rhs):
                    A = float(k) * f.K + float(s) * f.matrix(m)
                    z = 1 / A.diagonal()
                    x, ok = sla.cg(
                        A,
                        b,
                        rtol=1e-10,
                        M=sla.LinearOperator(A.shape, matvec=lambda v: z * v, dtype=float),
                    )
                    assert not ok and np.linalg.norm(A @ x - b) < 3e-10 * np.linalg.norm(b)
                t4.append(clock() - T)
        delta = sqrt(float(f.delta2(k, s)))
        yield dict(
            case=name,
            n=size,
            N=f.n,
            rhs=steps,
            repeats=repeat,
            direct=median(t1),
            jacobi=median(t4) if t4 else None,
            direct_excl_assembly=median(t3),
            shared=median(t2),
            ratio=median(t1) / median(t2),
            delta=delta,
            method=common.name,
            kappa_bound=(
                4
                if k == 0
                else (1 + delta)
                / (1 - delta)
                * (1 + float(f.chi(k, s)) if common.name == "five" else 1)
            ),
            max_iter=max(it for _, it, _ in Y),
            max_rel_residual=res,
            max_rel_difference=err,
        )


def write(rows, name):
    with open("fastdata/" + name + ".csv", "w") as stream:
        out = None
        for row in rows:
            if not out:
                out = csv.DictWriter(stream, fieldnames=list(row))
                out.writeheader()
            print(row, flush=True)
            out.writerow(row)
            stream.flush()


if __name__ == "__main__":
    args = list(map(int, sys.argv[1:])) or [96, 12, 3]
    write(run(*args), "selected" if args[0] >= 90 else "probe")
