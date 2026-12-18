# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Conforming piecewise linear elements. Mesh family with a common stiffness,
interpolation constant and independent choices of every rectangular diagonal.
Integer assembly and Arb inertia for the actual (nonaveraged) triangulations.
"""

import csv
import sys
from collections import defaultdict
from fractions import Fraction as Q
from math import lcm

import numpy as np
from flint import arb, ctx
from inertia import nested
from p1 import EXAMPLES, direct
from scipy import linalg as la
from scipy import sparse as sp
from scipy.sparse import linalg as sla


def koba(P, R, S):
    norm2 = lambda x, y: (x[0] - y[0]) ** 2 + (x[1] - y[1]) ** 2
    a, b, c = [Q(norm2(x, y)) for x, y in [(P, R), (R, S), (S, P)]]
    area2 = Q(((R[0] - P[0]) * (S[1] - P[1]) - (R[1] - P[1]) * (S[0] - P[0])) ** 2, 4)
    return a * b * c / (16 * area2) - (a + b + c) / 30 - area2 / 5 * (1 / a + 1 / b + 1 / c)


class Grid:
    """All mesh points (x,y) are integer multiples of 1/(n*D)."""

    def __init__(self, T, n, split):
        A, B, D = T.ints()
        if not (0 < A < D and n >= 3):
            raise ValueError("take the longest base; n >= 3")
        self.T, self.n, self.split = T, n, split
        self.den = n * D
        self.A, self.B, self.D = A, B, D
        self.scale = T.scale
        self.squares = []
        self.fixed = []
        # Each block is its own affine copy of a reference triangular lattice.
        if split:
            blocks = [((A, 0), (-A, 0), (0, B)), ((A, 0), (D - A, 0), (0, B))]
        else:
            blocks = [((0, 0), (D, 0), (A, B))]
        self.q = Q(0)
        for o, p, q in blocks:

            def v(i, j):
                return (n * o[0] + i * p[0] + j * q[0], n * o[1] + i * p[1] + j * q[1])

            self.q = max(self.q, koba(v(0, 0), v(1, 0), v(0, 1)) * T.scale / self.den**2)
            for i in range(n):
                for j in range(n - i):
                    a, b, c = v(i, j), v(i + 1, j), v(i, j + 1)
                    if j + i + 1 == n:
                        self.fixed.append((a, b, c))
                    else:
                        d = v(i + 1, j + 1)
                        if split:
                            self.squares.append((a, b, c, d))
                        else:
                            self.fixed.extend([(a, b, c), (d, c, b)])
        assert len(self.fixed) + 2 * len(self.squares) == (1 + int(split)) * n * n
        if split:
            assert len(self.squares) == n * (n - 1)

        def free(t):
            x, y = t
            return y > 0 and x * B > y * A and (n * D - x) * B > y * (D - A)

        pts = {t for e in self.fixed + self.squares for t in e if free(t)}
        self.pts = nested(sorted(pts))
        self.ids = {p: i for i, p in enumerate(self.pts)}
        self.N = len(pts)
        assert self.N == ((n - 1) ** 2 if split else (n - 1) * (n - 2) // 2)
        self.mul = lcm(
            24 * self.den**2 * T.scale.denominator,
            *(2 * abs(p[0] * q[1] - p[1] * q[0]) for _, p, q in blocks),
        )

    def triangles(self, flips):
        yield from self.fixed
        if len(self.squares) != len(flips):
            raise ValueError("wrong diagonal count")
        for (a, b, c, d), flag in zip(self.squares, flips):
            if flag:
                yield (a, b, d)
                yield (a, d, c)
            else:
                yield (a, b, c)
                yield (d, c, b)

    def assemble(self, flips):
        K = defaultdict(int)
        M = defaultdict(int)
        area = 0
        for tri in self.triangles(flips):
            a, b, c = tri
            det = abs((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]))
            assert det > 0 and self.mul % (2 * det) == 0
            area += det
            e = [(tri[t - 2][0] - tri[t - 1][0], tri[t - 2][1] - tri[t - 1][1]) for t in range(3)]
            k = self.mul // (2 * det)
            m = self.mul // (24 * self.den**2 * self.scale.denominator) * det * self.scale.numerator
            for s, p in enumerate(tri):
                i = self.ids.get(p)
                if i is None:
                    continue
                for t, q in enumerate(tri):
                    j = self.ids.get(q)
                    if j is None or j < i:
                        continue
                    K[i, j] += k * (e[s][0] * e[t][0] + e[s][1] * e[t][1])
                    M[i, j] += m * (1 + int(i == j))
        assert area == self.B * self.D * self.n**2
        return {a: k for a, k in K.items() if k}, dict(M)

    def choices(self, v, up):
        def val(p):
            return v[self.ids[p]] if p in self.ids else 0.0

        return [
            bool(((val(a) + val(d)) ** 2 > (val(b) + val(c)) ** 2) == up)
            for a, b, c, d in self.squares
        ]

    def to_sparse(self, A):
        ij, t = zip(*A.items())
        x = sp.coo_matrix(
            (np.array(t, dtype=float) / self.mul, np.array(ij).T), shape=(self.N,) * 2
        ).tocsr()
        return x + x.T - sp.diags(x.diagonal())

    def solve(self, K, M):
        A, B = self.to_sparse(K), self.to_sparse(M)
        if self.N <= 4:
            return la.eigh(A.toarray(), B.toarray(), subset_by_index=(0, 2))
        return sla.eigsh(A, M=B, k=3, sigma=0, tol=1e-12, v0=np.ones(self.N))

    def inertia(self, K, M, x, prec=128):
        with ctx.workprec(prec):
            d = [dict() for _ in self.pts]
            for a, m in M.items():
                d[a[0]][a[1]] = arb(K.get(a, 0) * x.denominator - x.numerator * m)
            assert K.keys() <= M.keys()
            z = arb(0)
            neg = 0
            for i in range(self.N):
                row = d[i]
                p = row.pop(i)
                if p < 0:
                    neg += 1
                elif not p > 0:
                    raise ArithmeticError("sign of pivot undecided")
                js = sorted(row)
                for l, j in enumerate(js):
                    w = row[j] / p
                    t = d[j]
                    for k in js[l:]:
                        t[k] = t.get(k, z) - w * row[k]
            return neg

    def bound(self, K, M, v, j):
        d = 10**9
        x = round(v * d)
        for radius in (2, 20, 200):
            lo, hi = Q(x - radius, d), Q(x + radius, d)
            for bits in (128, 256, 512):
                try:
                    negL = self.inertia(K, M, lo, bits)
                    negU = self.inertia(K, M, hi, bits)
                    break
                except ArithmeticError:
                    if bits == 512:
                        raise
            if negL < j <= negU:
                return lo, hi, lo / (1 + self.q * lo), hi, negL, negU, bits
        raise ArithmeticError("bracket failed")


def variants(g):
    f = [False] * len(g.squares)
    K, M = g.assemble(f)
    v, x = g.solve(K, M)
    yield ("height" if g.split else "uniform"), K, M, v, f
    if not g.split:
        assert max(abs(direct(g.T, g.n)[0] - v)) < 1.0e-7
        return
    assert all(t < 0 for (i, j), t in K.items() if i != j)
    degree = [1] * g.N
    for i, j in K:
        if i != j:
            degree[i] += 1
            degree[j] += 1
    assert max(degree) <= 5
    for name, up in [("large_mass", True), ("small_mass", False)]:
        flips = g.choices(x[:, 0], up)
        k, m = g.assemble(flips)
        assert k == K
        v2, _ = g.solve(k, m)
        if up:
            assert v2[0] <= v[0] + 1e-8
        yield name, k, m, v2, flips


def run(name, pairs):
    T = EXAMPLES[name]
    rows = []
    for m, n in pairs:
        for g in (Grid(T, m, False), Grid(T, n, True)):
            for kind, K, M, v, f in variants(g):
                for j, val in enumerate(v, 1):
                    lo, hi, L, U, negL, negU, bits = g.bound(K, M, val, j)
                    rows.append(
                        dict(
                            shape=name,
                            grid=kind,
                            n=g.n,
                            N=g.N,
                            j=j,
                            flips=sum(f),
                            K_nnz=2 * len(K) - g.N,
                            M_nnz=2 * len(M) - g.N,
                            C_squared=str(g.q),
                            C2_decimal=float(g.q),
                            disc_lo=str(lo),
                            disc_hi=str(hi),
                            il=negL,
                            iu=negU,
                            bits=bits,
                            cont_lo=str(L),
                            cont_hi=str(U),
                            L_float=float(L),
                            U_float=float(U),
                            width=float(U - L),
                            mask="".join(str(int(x)) for x in f),
                        )
                    )
                print(
                    name, kind, g.n, g.N, sum(f), float(g.q), v[0], rows[-3]["L_float"], flush=True
                )
    with open("data/mesh_" + name + ".csv", "w") as s:
        w = csv.DictWriter(s, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    run(sys.argv[1], [(10, 7)] if "--small" in sys.argv else [(10, 7), (51, 36)])
