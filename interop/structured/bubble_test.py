# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Assemble the enriched matrices independently via red-refined affine elements."""

import numpy as np
from design import Grid, variants
from enhance import improve, submat
from p1 import EXAMPLES
from scipy import linalg as la


def compare(g, f):
    K, M = g.assemble(f)
    n = g.N + len(f)
    A = np.zeros((2, n, n))
    B = A.copy()
    A[0, : g.N, : g.N] = g.to_sparse(K).toarray()
    A[1, : g.N, : g.N] = g.to_sparse(M).toarray()
    for i, j, a, b in submat(g, f):
        A[:, i, j] = A[:, j, i] = np.array([a, b]) / (2 * g.mul)
    eye = np.eye(n + 1, n)

    def dof(p):
        return eye[g.ids.get(p, n)]

    for i, tri in enumerate(g.triangles(f)):
        p, q, r = tri
        v = np.array(tri) * np.sqrt(float(g.scale)) / g.den
        a, b, c = map(dof, tri)
        l = (i - len(g.fixed)) // 2
        u = (a + b) / 2
        w = (b + c) / 2
        t = (c + a) / 2
        if l >= 0:
            x, y, s, d = g.squares[l]
            for P, Q, arr in [(p, q, u), (q, r, w), (r, p, t)]:
                if {P, Q} == ({x, d} if f[l] else {y, s}):
                    arr += eye[g.N + l]
        P, Q, R = v
        U, W, T = (P + Q) / 2, (Q + R) / 2, (R + P) / 2
        for tri2, vals in [
            ((P, U, T), (a, u, t)),
            ((Q, W, U), (b, w, u)),
            ((R, T, W), (c, t, w)),
            ((U, W, T), (u, w, t)),
        ]:
            pts = np.array(tri2)
            area = abs(la.det(pts[1:] - pts[0])) / 2
            grad = la.inv(np.column_stack((np.ones(3), pts)))[1:]
            V = np.array(vals)
            B[0] += area * (grad @ V).T @ (grad @ V)
            B[1] += area / 12 * V.T @ (np.eye(3) + np.ones((3, 3))) @ V
    assert abs(A - B).max() < 1e-11
    true = la.eigvalsh(B[0], B[1])[:3]
    for cnt, L, U, s in improve(g, K, M, f):
        assert min(np.array(list(map(float, U))) - true) > -1e-8
    print(g.n, sum(f), abs(A - B).max())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for T in (EXAMPLES["acute"], EXAMPLES["obtuse"], EXAMPLES["thin"]):
        g = Grid(T, 7, True)
        for kind, K, M, v, f in variants(g):
            compare(g, f)
