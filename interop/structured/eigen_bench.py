# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
import sys
from time import perf_counter as timer

import numpy as np
from common_eigen import approx, brackets, continuum_barrier, grams, mean_barrier, neg_trial, test
from design import Grid, variants
from p1 import EXAMPLES
from shared import Family
from solve_bench import write


def compare(tag, n=36):
    g = Grid(EXAMPLES[tag], n, True)
    fam = Family(g)
    if n == 36:
        # Generate once, then give identical masks and rational endpoints to both paths.
        masks = []
        endpoints = []
        for _, K, M, v, mask in variants(g):
            masks.append(mask)
            endpoints.append(brackets(v))
            k0, m0 = fam.exact(mask)
            if k0 != {i: 2 * t for i, t in K.items()} or m0 != {i: 2 * t for i, t in M.items()}:
                raise ValueError("family and mesh disagree")
    else:
        rng = np.random.default_rng(351)
        masks = [[False] * fam.q] + [rng.random(fam.q) < p for p in [0.35, 0.7]]
        endpoints = []
        for m in masks:
            v, _ = approx(g, fam.K, fam.matrix(m), 3)
            endpoints.append(brackets(v))
    systems = [fam.exact(m) for m in masks]
    if len(systems) != 3 or any(len(b) != 3 for b in endpoints):
        raise ValueError("expected three masks and three levels per mask")
    # Same matrices and rational endpoints; include construction of the proposed vectors in new method.
    start = timer()
    for (K, M), pairs in zip(systems, endpoints):
        for j, (a, b) in enumerate(pairs, 1):
            if neg_trial(g, K, M, a) != j - 1 or neg_trial(g, K, M, b) != j:
                raise ArithmeticError("wrong inertia")
    base = timer() - start
    start = timer()
    barrier = mean_barrier(fam)
    cost = timer() - start
    Gs = []
    for (K, M), pairs in zip(systems, endpoints):
        v, X = approx(g, fam.K, g.to_sparse(M) * 0.5, 3)
        G = grams(K, M, v, X)
        Gs.append(G)
        test(G, barrier.theta, pairs)
    new = timer() - start
    start = timer()
    h = {"acute": 10, "obtuse": 16, "thin": 32}[tag]
    coarse = continuum_barrier(Grid(g.T, h, True))
    sm = timer() - start
    for forms, pairs in zip(Gs, endpoints):
        test(forms, coarse.theta, pairs)
    return dict(
        case=tag,
        n=n,
        N=g.N,
        intervals=9,
        old_ldl=18,
        new_ldl=1,
        old_sec=base,
        mean_sec=new,
        barrier_only=cost,
        theta=float(barrier.theta),
        speedup=base / new,
        coarse_N=(h - 1) ** 2,
        coarse_theta=float(coarse.theta),
        coarse_sec=sm + new - cost,
        coarse_ratio=base / (sm + new - cost),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("checks required")
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 36
    write(
        (compare(z, n) for z in (["acute", "obtuse", "thin"] if n == 36 else ["obtuse"])),
        "eig" + str(n),
    )
