# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Regression and failure-mode tests. Results generated under private temporary paths."""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path
from subprocess import run as execute
from tempfile import TemporaryDirectory

import numpy as np
from common_eigen import approx, brackets, grams, mean_barrier, test
from design import Grid
from p1 import EXAMPLES
from run_linear import run
from shared import Family


def check_models():
    cfg = dict(
        n=8,
        cases=[
            dict(mask="height", point_loads=[[4, 1], [3, -2]]),
            dict(mask="reverse", point_loads=[[4, 1], [3, -2]]),
            dict(mask="alternating", point_loads=[[1, 1], [4, 1], [17, -1]], denominator=3),
        ],
    )
    for k, s in [(0, 1), (1, 0), (1, 15), ("1/200", 1)]:
        c = dict(cfg, kappa=k, sigma=s, vertices=[[2, 1], [-3, 5], [-1, -2]])
        for r in c["cases"]:
            r.pop("extrema", None)
        sol = run(c)
        assert all(
            0 <= Q(x["error_energy_squared"][0]) <= Q(x["error_energy_squared"][1])
            for x in sol["solutions"]
        )
        fixed = run(dict(c, cases=c["cases"][:1]))
        assert fixed["solutions"][0]["solver"] == "fixed"
        v = sol["solutions"][0]["compliance"]
        w = fixed["solutions"][0]["compliance"]
        assert max(Q(v[0]), Q(w[0])) <= min(Q(v[1]), Q(w[1]))
    print("fixed and shared, all 4 operators, scaled and rotated input: pass")


def cli():
    with TemporaryDirectory() as tmp:
        for a, b, n in [(".30", ".26", 36), (".35", ".10", 36), (".35", ".86", 7)]:
            pairs = []
            for opt in [[], ["--full-ldl"]]:
                dst = Path(tmp) / f"run-{a}-{b}-{len(opt)}"
                execute(
                    [
                        sys.executable,
                        Path(__file__).with_name("make_mesh.py"),
                        "0",
                        "0",
                        "1",
                        "0",
                        a,
                        b,
                        "--budget",
                        str((n - 1) ** 2),
                        "--all",
                        "--certify",
                        "--out",
                        str(dst),
                        *opt,
                    ],
                    check=True,
                    stdout=-1,
                )
                doc = json.load(open(dst / "intervals.json"))
                pairs.append(
                    [
                        tuple(p[k] for k in ("mesh", "j", "disc_L", "disc_U", "cont_L", "cont_U"))
                        for p in doc["records"]
                    ]
                )
                if not opt:
                    print(a, b, n, "joint intervals", sum("theta" in r for r in doc["records"]))
            assert pairs[0] == pairs[1]
    print("new and legacy CLI intervals identical")


def negative():
    g = Grid(EXAMPLES["obtuse"], 12, True)
    f = Family(g)
    b = mean_barrier(f)
    K, M = f.exact([False] * f.q)
    vals, V = approx(g, f.K, g.to_sparse(M) * 0.5, 3)
    G = grams(K, M, vals, V)
    proposals = brackets(vals)
    assert test(G, b.theta, proposals)

    def expect_failure(fun):
        try:
            fun()
        except (ArithmeticError, ValueError):
            return
        raise AssertionError("accepted invalid certificate")

    expect_failure(
        lambda: test(G, b.theta, [(proposals[0][0] + 1, proposals[0][1] + 2)] + proposals[1:])
    )
    expect_failure(
        lambda: test(G, b.theta, [(proposals[0][0] - 1, proposals[0][1] - 1)] + proposals[1:])
    )
    expect_failure(lambda: test(G, b.theta, []))
    expect_failure(lambda: grams(K, M, vals, V[:, [0, 0, 2]]))
    expect_failure(lambda: b.require(Grid(EXAMPLES["obtuse"], 13, True)))
    expect_failure(lambda: b.require(Grid(EXAMPLES["acute"], 12, True)))
    expect_failure(lambda: f.exact([False]))
    expect_failure(lambda: f.exact([2] * f.q))
    print("rejected 8 incorrect inputs")
    # A repeated eigenvalue inside the target block does not require internal spectral gaps.
    K2 = {(i, i): a for i, a in enumerate([1, 2, 2, 9])}
    M2 = {(i, i): 1 for i in range(4)}
    A = np.eye(4, 3)
    A[1:3, 1:3] = [[0.6, -0.8], [0.8, 0.6]]
    assert test(grams(K2, M2, [1.0, 2.0, 2.0], A), Q(4), brackets([1.0, 2.0, 2.0]))
    print("repeated value and rotated basis: pass")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    from heat import evolve

    assert len(list(evolve(5, 18))) == 18
    print("18 exact rational steps on a 16-dimensional system: pass")
    check_models()
    negative()
    cli()
