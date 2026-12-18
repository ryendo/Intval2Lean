# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""CLI for arbitrary triangles, signed loads and changing orientations.
Points are in physical coordinates."""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
from make_mesh import choose
from robust import robust
from shared import Family, Select, combine, error_bound, mv


def parse(x):
    return Q(str(x))


def run(config):
    vertices = config["vertices"]
    n = int(config["n"])
    if n < 3:
        raise ValueError("n >= 3")
    grids, xy = choose(vertices, (n - 1) ** 2)
    g = grids[1]
    f = Family(g)
    k, s = map(parse, [config["kappa"], config["sigma"]])
    pts = [[str(x) for x in xy(g, p)] for p in g.pts]
    rect = [[g.ids.get(p, -1) for p in r] for r in g.squares]
    records = config["cases"]

    def mask(info):
        p = info.get("mask", "height")
        if p == "height":
            return [False] * f.q
        if p == "reverse":
            return [True] * f.q
        if p == "alternating":
            return [i % 2 == 0 for i in range(f.q)]
        if len(p) != f.q or any(x not in "01" for x in p):
            raise ValueError("invalid mask")
        return [t == "1" for t in p]

    masks = [mask(x) for x in records]
    if not masks:
        raise ValueError("at least one case")
    fixed = masks[0] if all(m == masks[0] for m in masks) else None
    solver = Select(f, k, s, fixed)
    results = []
    for case, m in zip(records, masks):
        # General integer load vector divided by a common positive denominator.
        F = case.get("load")
        if F is None:
            F = [0] * f.n
            for i, v in case["point_loads"]:
                if type(i) != int or not 0 <= i < f.n:
                    raise ValueError("node index")
                F[i] += v
        d = case.get("denominator", 1)
        if type(d) != int or d <= 0 or len(F) != f.n or any(type(t) != int for t in F):
            raise ValueError("load data")
        q = 2**50
        X, it, res = solver.solve(m, np.asarray(F, dtype=float) / d)
        xx = [round(t * q * d) for t in X]
        y = [v * q for v in F]
        U, h, M = combine(f, m, k, s)
        R = [h * t - a for t, a in zip(y, mv(U, xx))]
        v, _, _ = solver.solve(m, np.asarray(R, float) / h)
        b = error_bound(f, m, k, s, y, xx, d * q, [round(t) for t in v])
        record = dict(
            solver=solver.name,
            iterations=it,
            relative_residual=float(res),
            solution_int=xx,
            denominator=d * q,
            mask="".join(str(int(t)) for t in m),
            error_energy_squared=[str(b["lo"]), str(b["hi"])],
            compliance=[str(b["compliance_lo"]), str(b["compliance_hi"])],
        )
        if case.get("extrema"):
            if k <= 0 or s <= 0:
                raise ValueError("extrema currently require positive coefficients")
            if solver.name == "average":
                fac = solver.common
            else:
                fac = f.solver(k, s)
            a = fac.LU.solve(np.asarray(F, float) / d)
            ce, mx = robust(f, k, s, y, [round(t * q * d) for t in a], d * q)
            record["global"] = {i: str(t) for i, t in ce.items()}
            record["max_mask"] = "".join(str(int(t)) for t in mx)
        results.append(record)
    return dict(
        source=config,
        N=f.n,
        free_nodes=pts,
        rectangles_zero_based_boundary_minus_one=rect,
        solutions=results,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    data = run(json.loads(Path(sys.argv[1]).read_text(), parse_float=str))
    with open(sys.argv[2], "x") as file:
        json.dump(data, file, indent=2)
    for item in data["solutions"]:
        print(
            item["solver"],
            item["iterations"],
            item["relative_residual"],
            float(Q(item["error_energy_squared"][1])),
        )
