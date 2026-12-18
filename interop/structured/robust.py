# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Uniform bounds on compliance b' A^-1 b for every independent diagonal pattern.
The rigorous bounds use integers and rational arithmetic; floating solves propose vectors only."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import lcm

import numpy as np
from design import Grid
from heat import ceil_root
from p1 import EXAMPLES
from shared import Family, dot, error_bound, mv, paths
from solve_bench import write


def robust(f, k, s, F, X, scale):
    k, s = Q(k), Q(s)
    if not (k > 0 and s > 0 and type(scale) == int and scale > 0):
        raise ValueError("positive coefficients")
    if len(F) != f.n or len(X) != f.n or any(type(u) != int for u in X + F):
        raise ValueError("integer data")
    d = lcm(k.denominator, s.denominator)
    h = f.unit * d
    Y = [int(k * d) * u + int(s * d) * v for u, v in zip(mv(f.Kint, X), mv(f.Mint, X))]
    r = [h * x - y for x, y in zip(F, Y)]
    e = Q(dot(X, Y), h * scale**2)
    base = 2 * Q(dot(F, X), scale**2) - e
    cost = 0
    maximize = []
    x = X + [0]
    # Local mixed components, in units of the area divided by 24.
    sums = defaultdict(lambda: [0, 0])
    for (a, b, c, t), z in zip(f.ends, f.t):
        p = x[a] + x[b]
        q = x[c] + x[t]
        gain = z * (p * p - q * q)
        cost += abs(gain)
        maximize.append(gain < 0)
        sums[z][0] += (p + q) ** 2
        sums[z][1] += (p - q) ** 2
    g = Q(cost, f.unit * scale**2) * s
    # Local dual norm on the sum and mixed channels; exact even for varying widths.
    area_map = {}
    for rect, z in zip(f.g.squares, f.t):
        a, b, c, _ = rect
        if z not in area_map:
            W = abs(b[0] - a[0])
            H = abs(c[1] - a[1])
            area_map[z] = (Q(W, H) + Q(H, W)) / Q(24 * z, f.unit)
    t = Q(0)
    for z, (a, b) in sums.items():
        mu = area_map[z]
        t += (
            Q(z, f.unit * scale**2)
            * s
            / (3 * s + 36 * k * mu)
            * (3 * s * a / 2 + (s / 2 + 6 * k * mu) * b)
        )
    # For the central residual P >= k K. Two independent chain estimates.
    if any(r):
        a, b = [paths(f.g, r, u) for u in (False, True)]
        U = a * b / ((a + b) * (h * scale) ** 2 * k)
    else:
        U = Q(0)
    delta = ceil_root(f.delta2(k, s))
    if not 0 <= delta < 1:
        raise ArithmeticError("invalid ratio")
    rem = (ceil_root(U) + ceil_root(t)) ** 2 / (1 - delta)
    assert 0 <= t <= f.delta2(k, s) * e
    return dict(
        base=base,
        gain=g,
        rem=rem,
        all_min_lo=base - g,
        all_min_hi=base - g + rem,
        all_max_lo=base + g,
        all_max_hi=base + g + rem,
    ), maximize


def check_pattern(f, k, s, F, scale, mask, solver):
    v, _, _ = solver.solve(mask, np.asarray(F, float) / scale, rtol=1e-11)
    X = [round(t * scale) for t in v]
    return error_bound(f, mask, k, s, F, X, scale)


def experiment(n, k=1, s=15):
    f = Family(Grid(EXAMPLES["obtuse"], n, True))
    rng = np.random.default_rng(1101)
    scale = 2**48
    F = [int(v) * scale for v in rng.integers(-32, 32, f.n)]
    sol = f.solver(k, s)
    X = [round(t * scale) for t in sol.LU.solve(np.asarray(F, float) / scale)]
    cert, upper = robust(f, k, s, F, X, scale)
    lower = [not b for b in upper]
    un = check_pattern(f, k, s, F, scale, upper, sol)
    ln = check_pattern(f, k, s, F, scale, lower, sol)
    assert un["compliance_hi"] <= cert["all_max_hi"]
    assert ln["compliance_lo"] >= cert["all_min_lo"]
    if n == 3:
        # Exhaustion is only a test on the six rectangles of this grid.
        L = []
        U = []
        for mask in product((True, False), repeat=f.q):
            cc = check_pattern(f, k, s, F, scale, mask, sol)
            L.append(cc["compliance_lo"])
            U.append(cc["compliance_hi"])
        assert min(L) >= cert["all_min_lo"] and max(U) <= cert["all_max_hi"]
        assert min(U) <= cert["all_min_hi"] and max(L) >= cert["all_max_lo"]
    cert["all_min_hi"] = min(cert["all_min_hi"], ln["compliance_hi"])
    cert["all_max_lo"] = max(cert["all_max_lo"], un["compliance_lo"])
    return dict(
        N=f.n,
        choices_power_2=f.q,
        base_dec=float(cert["base"]),
        gain_dec=float(cert["gain"]),
        rem_dec=float(cert["rem"]),
        min_rel_gap=float((cert["all_min_hi"] - cert["all_min_lo"]) / cert["all_min_lo"]),
        max_rel_gap=float((cert["all_max_hi"] - cert["all_max_lo"]) / cert["all_max_lo"]),
        **{x: str(y) for x, y in cert.items()},
        max_candidate="".join(str(int(t)) for t in upper),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("checks required")
    write((experiment(n) for n in [3, 12, 36, 72]), "compliance")
