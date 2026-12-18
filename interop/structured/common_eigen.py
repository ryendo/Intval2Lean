# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Simultaneous enclosures with one strict inertia check and small integer forms.
No inverses of a consistent mass matrix are evaluated in the proof step."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt, lcm

import numpy as np
from flint import fmpz_mat
from scipy.sparse import linalg as sla
from shared import dot, mv


def neg_trial(g, K, M, b):
    for bits in (128, 256, 512):
        try:
            return g.inertia(K, M, b, bits)
        except ArithmeticError:
            if bits == 512:
                raise
    raise ArithmeticError("no count")


def approx(g, K, M, d):
    if d >= g.N - 1:
        from scipy.linalg import eigh

        return eigh(K.toarray(), M.toarray(), subset_by_index=(0, d - 1))
    v0 = np.random.default_rng(448).normal(size=g.N)
    return sla.eigsh(K, M=M, k=d, sigma=0.0, which="LM", v0=v0, tol=5e-15)


def mat(A):
    return fmpz_mat(A)


def diag(z):
    return mat([[0 if i != j else x for j in range(len(z))] for i, x in enumerate(z)])


def pd(A, first, last):
    b = A.tolist()
    return all(
        mat([row[first:q] for row in b[first:q]]).det() > 0 for q in range(first + 1, last + 1)
    )


def small(X, Y):
    return mat([[dot(x, y) for y in Y] for x in X])


def grams(K, M, vals, X):
    k = X.shape[1]
    n = X.shape[0]
    # Nodal vectors are independent proposals. Rounding does not require directed rounding.
    V = [[round(float(x) * 2**52) for x in col] for col in X.T]
    L = [mv(K, x) for x in V]
    B = [mv(M, x) for x in V]
    den = 10**11
    s = [round(float(y) * den) for y in vals]
    R = [[den * a - c * b for a, b in zip(u, v)] for u, v, c in zip(L, B, s)]
    D = [M[i, i] for i in range(n)]
    if min(D) <= 0:
        raise ValueError("zero diagonal")
    d = lcm(*set(D))
    W = [[2 * (d // t) * x for t, x in zip(D, row)] for row in R]
    A = small(V, L)
    G = small(V, B)
    S = diag(s)
    # Z/(den^2*d) majorizes V' K M^(-1) K V.
    Z = small(W, R) + ((S * A + A * S) * den - S * G * S) * d
    if not pd(G, 0, k):
        raise ArithmeticError("dependent trial columns")
    return A, G, Z, den * den * d


def test(forms, theta, brackets):
    A, B, Z, d = forms
    k = A.nrows()
    if not 0 < len(brackets) <= k:
        raise ValueError("empty or oversized block")
    for j, (lo, hi) in enumerate(brackets, 1):
        if not 0 < lo < hi < theta:
            raise ArithmeticError("bad endpoints or separation")
        # Upper trial on first j columns
        if not pd(B * hi.numerator - A * hi.denominator, 0, j):
            raise ArithmeticError("upper form not positive")
        t = theta + lo
        v = theta * lo
        e = lcm(d, t.denominator, v.denominator)
        H = A * int(t * e) - B * int(v * e) - Z * (e // d)
        if not pd(H, j - 1, k):
            raise ArithmeticError("lower form not positive")
    return True


def brackets(vals, digits=9, radius=2):
    mult = 10**digits
    return [
        (Q(round(t * mult) - radius, mult), Q(round(t * mult) + radius, mult)) for t in vals[:3]
    ]


def enclose(forms, theta, vals, digits=9):
    for r in [2, 8, 32, 128, 512, 2048, 8192, 32768]:
        b = brackets(vals, digits, r)
        try:
            test(forms, theta, b)
        except ArithmeticError:
            continue
        return b
    raise ArithmeticError("refine eigenvectors or increase separation")


@dataclass(frozen=True)
class Barrier:
    k: int
    theta: Q
    shift: Q
    count: int
    source: str
    T: object
    n: int

    def require(self, g):
        if not (g.T == self.T and 0 < self.k <= g.N and self.count <= self.k and self.theta > 0):
            raise ValueError("inapplicable separator")
        if self.source == "mean" and (self.n != g.n or not g.split):
            raise ValueError("wrong family")
        if self.source not in ("mean", "continuous"):
            raise ValueError("unrecognized separator")


def mean_barrier(f, k=3):
    if not 0 < k < f.n:
        raise ValueError("need k+1 modes")
    v, _ = approx(f.g, f.K, f.M, k + 1)
    b = Q(round(float(v[k]) * 999 / 1000 * 10**6), 10**6)
    count = neg_trial(f.g, f.Kint, f.Mint, b)
    if count > k:
        raise ArithmeticError("barrier too high")
    # theta/(b-theta) <= 3 sqrt(mu/b) is a sufficient exact inequality.
    q = b / (9 * f.mu)
    p = 2**30
    upper = Q(isqrt(q.numerator * p * p // q.denominator) + 1, p)
    theta = b / (1 + upper)
    if not 0 < theta < b or theta**2 * b > 9 * f.mu * (b - theta) ** 2:
        raise ArithmeticError("transfer failed")
    return Barrier(k, theta, b, count, "mean", f.g.T, f.g.n)


def continuum_barrier(g, k=3):
    # Use only with the analytic conforming projection bound for this mesh.
    if not 0 < k < g.N:
        raise ValueError("need k+1 modes")
    K, M = g.assemble([False] * len(g.squares))
    v, _ = approx(g, g.to_sparse(K), g.to_sparse(M), k + 1)
    b = Q(round(float(v[k]) * 999 / 1000 * 10**6), 10**6)
    count = neg_trial(g, K, M, b)
    if count > k or b <= 0:
        raise ArithmeticError("absent lower bound")
    return Barrier(k, b / (1 + g.q * b), b, count, "continuous", g.T, g.n)


def certify_grid(g, K, M, scale, barrier, digits=9, proposed=None):
    # K,M must be the exact integer assembly of g with same factor.
    barrier.require(g)
    A, H = g.to_sparse(K) * (g.mul / scale), g.to_sparse(M) * (g.mul / scale)
    v, V = approx(g, A, H, barrier.k)
    G = grams(K, M, v, V)
    if proposed is not None:
        if len(proposed) != 3:
            raise ValueError("three endpoints required")
        test(G, barrier.theta, proposed)
        return proposed
    return enclose(G, barrier.theta, v, digits)


def certify_family(f, masks, k=3, digits=9):
    if k < 3:
        raise ValueError("need at least three modes")
    barrier = mean_barrier(f, k)
    result = []
    for mask in masks:
        K, M = f.exact(mask)
        result.append(certify_grid(f.g, K, M, f.unit, barrier, digits))
    return barrier, result
