# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
if not __debug__:
    raise RuntimeError("assertions must be enabled")

from fractions import Fraction as Q

import numpy as np
import scipy.linalg as la
from design import Grid
from flint import fmpq_mat
from p1 import EXAMPLES
from shared import Family, combine, error_bound, mv, paths, strips

rng = np.random.default_rng(3311)
for tag in ["acute", "obtuse", "thin"]:
    g = Grid(EXAMPLES[tag], 7, True)
    f = Family(g)
    A = []
    for vert in (True, False):
        L = np.zeros((g.N, g.N))
        for ids, weights in strips(g, vert):
            v = [-1] + ids + [-1]
            for i, j, w in zip(v, v[1:], weights):
                if i >= 0:
                    L[i, i] += float(w)
                if j >= 0:
                    L[j, j] += float(w)
                if min(i, j) >= 0:
                    L[i, j] -= float(w)
                    L[j, i] -= float(w)
        A.append(L)
        v = np.arange(g.N)
        assert abs(float(paths(g, v.tolist(), vert)) - v @ la.solve(L, v)) < 1e-8
    assert np.max(abs(sum(A) - f.K.toarray())) < 1e-12
    for mask in [[0] * f.q, [1] * f.q, rng.random(f.q) < 0.5]:
        K, M = g.assemble(mask)
        a, b = f.exact(mask)
        assert a == {ij: 2 * t for ij, t in K.items()} and b == {ij: 2 * t for ij, t in M.items()}
        assert abs(f.matrix(mask) - g.to_sparse(M)).max() < 1e-13
        for k, s in [(1, 0), (1, 10), (Q(1, 500), 1), (0, 1)]:
            T = float(k) * f.K + float(s) * f.matrix(mask)
            r = f.solver(k, s)
            lam = la.eigvalsh(T.toarray(), r.A.toarray())
            assert max(abs(lam - 1)) <= float(r.d2) ** 0.5 + 1e-11
            F = rng.integers(-10, 10, g.N).tolist()
            x, it, err = r.solve(mask, np.array(F, float))
            scale = 2**38
            Fi = [j * scale for j in F]
            Xi = [round(t * scale) for t in x]
            C, h, _ = combine(f, mask, k, s)
            R = [h * y - x for y, x in zip(Fi, mv(C, Xi))]
            y = r.LU.solve(np.array(R, float) / h)
            cert = error_bound(f, mask, k, s, Fi, Xi, scale, [round(t) for t in y])
            B = fmpq_mat(
                [[C.get((min(i, j), max(i, j)), 0) for j in range(f.n)] for i in range(f.n)]
            )
            z = fmpq_mat([[t] for t in F])
            compliance = Q(str((z.transpose() * B.solve(z))[0, 0])) * h
            assert cert["compliance_lo"] <= compliance <= cert["compliance_hi"]
    print(tag, "passed")
