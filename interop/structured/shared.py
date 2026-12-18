# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Five-point stiffness and two scalar channels per rectangle. Coordinates match design.Grid."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import groupby

import numpy as np
from scipy import sparse as sp
from scipy.sparse import linalg as sla


class Family:
    def __init__(self, g):
        if not g.split:
            raise ValueError("height split required")
        self.g = g
        self.n = g.N
        self.q = len(g.squares)
        # Integer coefficients in units of 1/(2*g.mul).
        K, M = g.assemble([False] * self.q)
        self.Kint = {ij: 2 * x for ij, x in K.items()}
        self.Mint = {ij: 2 * x for ij, x in M.items()}
        weights = []
        self.ends = []
        minc = None
        for a, b, c, d in g.squares:
            dx = abs(b[0] - a[0])
            dy = abs(c[1] - a[1])
            area = Q(dx * dy, g.den * g.den) * g.scale
            z = area * (2 * g.mul) / 24
            if z.denominator != 1:
                raise ArithmeticError("mass unit")
            t = int(z)
            weights.append(t)
            mu = (Q(dx, dy) + Q(dy, dx)) / area
            minc = mu if minc is None else min(minc, mu)
            self.ends.append(tuple(g.ids.get(v, g.N) for v in (a, d, b, c)))
        self.unit = 2 * g.mul
        self.mu = minc
        self.t = weights
        self._update(self.Mint, [1] * self.q)
        self.K = g.to_sparse(self.Kint) * 0.5
        self.M = g.to_sparse(self.Mint) * 0.5
        self.weight = np.asarray(weights, float) / self.unit
        # Each row in B sums two opposite corner values, including zero trace.
        ar = np.asarray(self.ends, dtype=np.int64).ravel()
        ok = ar < g.N
        self.B = sp.csr_matrix(
            (np.ones(ok.sum()), (np.arange(4 * self.q)[ok] // 2, ar[ok])), shape=(2 * self.q, g.N)
        )
        self.Bt = self.B.T.tocsr()

    def _update(self, D, signs):
        for (a, d, b, c), z, s in zip(self.ends, self.t, signs, strict=True):
            for i, j, k in [(a, d, z * s), (b, c, -z * s)]:
                if i < self.n:
                    D[i, i] = D.get((i, i), 0) + k
                if j < self.n:
                    D[j, j] = D.get((j, j), 0) + k
                if i < self.n and j < self.n:
                    pair = min(i, j), max(i, j)
                    D[pair] = D.get(pair, 0) + k

    def signs(self, f):
        x = np.asarray(f)
        if x.shape != (self.q,) or not np.all((x == 0) | (x == 1)):
            raise ValueError("orientation mask")
        return 2 * x.astype(int) - 1

    def exact(self, f):
        D = self.Mint.copy()
        self._update(D, self.signs(f).tolist())
        return self.Kint, {ij: v for ij, v in D.items() if v}

    def delta(self, f):
        z = self.signs(f) * self.weight
        return np.column_stack((z, -z)).ravel()

    def matrix(self, f):
        z = self.delta(f)
        m = self.M + self.Bt @ self.B.multiply(z[:, None]).tocsr()
        m.eliminate_zeros()
        return m

    def matvec(self, f):
        z = self.delta(f)

        def prod(x):
            y = self.B @ x
            return self.M @ x + self.Bt @ (z * y if y.ndim == 1 else z[:, None] * y)

        return prod

    def delta2(self, k, s):
        k, s = Q(k), Q(s)
        if k < 0 or s < 0 or k + s == 0:
            raise ValueError("nonnegative nonzero pencil")
        return s / (3 * s + 36 * k * self.mu) if s else Q(0)

    def solver(self, k, s, kind="average"):
        return CommonSolve(self, k, s, kind)

    def chi(self, k, s):
        T = self.g.T
        return Q(s) * max(T.a, 1 - T.a, T.b) ** 2 * T.scale / (4 * Q(k) * self.g.n**2)


class CommonSolve:
    def __init__(self, fam, k, s, kind="average"):
        self.fam = fam
        self.d2 = fam.delta2(k, s)
        self.k = float(k)
        self.s = float(s)
        self.A = (self.k * fam.K + self.s * fam.M).tocsc()
        if kind not in ("average", "five"):
            raise ValueError("method")
        if kind == "five" and not self.k:
            raise ValueError("require diffusion")
        self.kind = kind
        self.pre = (
            self.A
            if kind == "average"
            else (self.k * fam.K + sp.diags(self.s * 2 * fam.M.diagonal())).tocsc()
        )
        self.LU = sla.splu(self.pre, permc_spec="COLAMD", diag_pivot_thresh=0.0)
        self.P = sla.LinearOperator(self.A.shape, matvec=self.LU.solve, dtype=float)

    def solve(self, mask, b, rtol=1e-10, maxiter=100, shift=None):
        # Optional new diffusion multiplier for a variable-step implicit solve.
        k = self.k if shift is None else float(shift)
        if k < 0 or k + self.s == 0:
            raise ValueError("bad shift")
        if self.s == 0:
            x = self.LU.solve(b) * (self.k / k)
            return (
                x,
                1,
                float(np.linalg.norm(k * (self.fam.K @ x) - b) / max(np.linalg.norm(b), 1e-300)),
            )
        z = self.fam.delta(mask) * self.s
        B, Bt = self.fam.B, self.fam.Bt

        def apply(x):
            y = self.A @ x + Bt @ (z * (B @ x))
            if k != self.k:
                y += (k - self.k) * (self.fam.K @ x)
            return y

        A = sla.LinearOperator(self.A.shape, dtype=float, matvec=apply)
        record = []
        x, flag = sla.cg(
            A,
            b,
            rtol=rtol,
            atol=0.0,
            maxiter=maxiter,
            M=self.P,
            callback=lambda v: record.append(1),
        )
        rel = np.linalg.norm(apply(x) - b) / max(np.linalg.norm(b), 1e-300)
        if flag or not np.isfinite(rel) or rel > 5 * rtol:
            raise ArithmeticError((flag, rel))
        return x, len(record), rel


def strips(g, vertical):
    # A line has two Dirichlet endpoints including the inclined edge.
    A, B, D, n = g.A, g.B, g.D, g.n
    I = g.ids
    if vertical:
        for sign, w in [(-1, A), (1, D - A)]:
            for i in range(int(sign > 0), n - 1):
                x = n * A + sign * i * w
                ids = [I[x, j * B] for j in range(1, n - i)]
                c = Q(w, B) if i else Q(D, 2 * B)
                yield ids, [c] * (len(ids) + 1)
    else:
        for j in range(1, n):
            y = j * B
            m = n - j
            ids = [I[n * A + t * (A if t < 0 else D - A), y] for t in range(1 - m, m)]
            yield ids, [Q(B, A)] * m + [Q(B, D - A)] * m


def paths(g, r, vertical):
    """Exact inverse energy of a union of Dirichlet chains. r is integral."""
    total = Q(0)
    for ids, C in strips(g, vertical):
        x = a = b = d = 0
        for group, segments in groupby(enumerate(C), lambda p: p[1]):
            s = t = m = 0
            for j, c in segments:
                if j:
                    x += r[ids[j - 1]]
                s += x
                t += x * x
                m += 1
            a += m / group
            b += s / group
            d += t / group
        total += d - b * b / a
    return total


def dot(x, y):
    return sum(i * j for i, j in zip(x, y, strict=True))


def mv(A, x):
    y = [0] * len(x)
    for (i, j), v in A.items():
        y[i] += v * x[j]
        if i != j:
            y[j] += v * x[i]
    return y


def combine(family, mask, k, s):
    K, M = family.exact(mask)
    k, s = Q(k), Q(s)
    from math import lcm

    d = lcm(k.denominator, s.denominator)
    a, b = int(d * k), int(d * s)
    C = {ij: a * v for ij, v in K.items()}
    for ij, m in M.items():
        C[ij] = C.get(ij, 0) + b * m
    return C, d * family.unit, M


def error_bound(family, mask, k, s, F, X, scale, correction=None):
    """Integer F,X,correction represent f,x,v after division by scale.
    Returns squared A-energy bounds and the exact compliance interval."""
    if type(scale) != int or scale <= 0 or any(type(i) != int for i in F + X):
        raise ValueError("integer inputs")
    if len(F) != family.n or len(X) != family.n:
        raise ValueError("dimension")
    family.delta2(k, s)
    k, s = Q(k), Q(s)
    C, h, M = combine(family, mask, k, s)
    r = [h * y - x for y, x in zip(F, mv(C, X))]
    base = Q(dot(F, X) * h + dot(X, r), h * scale**2)
    V = correction if correction is not None else [0] * family.n
    if len(V) != family.n or any(type(i) != int for i in V):
        raise ValueError("bad correction")
    CV = mv(C, V)
    t = [x - y for x, y in zip(r, CV)]
    change = Q(2 * dot(V, r) - dot(V, CV), h * scale**2)

    def caps(t):
        if not any(t):
            return Q(0), []
        U = []
        if k:
            for axis in (False, True):
                U.append(paths(family.g, t, axis) / k)
        if s:
            groups = defaultdict(int)
            for i, x in enumerate(t):
                groups[M[i, i]] += x * x
            U.append(sum(Q(2 * z * family.unit, d) for d, z in groups.items()) / s)
        final = 1 / sum(1 / u for u in U) / (h * scale) ** 2
        return final, [u / (h * scale) ** 2 for u in U]

    c0, raw = caps(r)
    cap, _ = caps(t)
    lower = max(Q(0), change)
    if any(t):
        lower = max(lower, change + Q(dot(t, t) ** 2, dot(t, mv(C, t)) * h * scale**2))
    upper = min(c0, change + cap)
    if upper < lower:
        raise ArithmeticError("inconsistent enclosures")
    return dict(
        lo=lower,
        hi=upper,
        raw=c0,
        channels=raw,
        compliance_lo=base + lower,
        compliance_hi=base + upper,
    )


class Select:
    """Reuse exactly on fixed systems. Otherwise use a simple deterministic strategy."""

    def __init__(self, family, k, s, fixed_mask=None):
        self.fam = family
        self.d2 = family.delta2(k, s)
        self.k = float(k)
        self.s = float(s)
        self.fixed = None
        if fixed_mask is not None or not s:
            self.name = "fixed"
            if s:
                self.fixed = family.signs(fixed_mask)
            self.A = self.k * family.K
            if s:
                self.A = self.A + self.s * family.matrix(fixed_mask)
            self.factor = sla.splu(self.A.tocsc(), permc_spec="COLAMD", diag_pivot_thresh=0.0)
        elif k == 0:
            self.name = "diagonal"
        else:
            self.name = "five" if family.chi(k, s) <= Q(1, 4) else "average"
            self.common = family.solver(k, s, self.name)

    def solve(self, mask, b, rtol=1e-10):
        if self.name in ("average", "five"):
            return self.common.solve(mask, b, rtol=rtol)
        if self.name == "fixed":
            if self.fixed is not None and not np.array_equal(self.fixed, self.fam.signs(mask)):
                raise ValueError("factor only valid for one mask")
            x = self.factor.solve(np.asarray(b, dtype=float))
            n = 1
            A = self.A
        else:
            A = self.s * self.fam.matrix(mask)
            z = 1 / A.diagonal()
            cnt = []
            x, flag = sla.cg(
                A,
                b,
                rtol=rtol,
                atol=0.0,
                M=sla.LinearOperator(A.shape, matvec=lambda v: z * v, dtype=float),
                callback=lambda v: cnt.append(1),
            )
            if flag:
                raise ArithmeticError("iteration error")
            n = len(cnt)
        rel = np.linalg.norm(A @ x - b) / max(np.linalg.norm(b), 1e-300)
        if not np.isfinite(rel) or rel > 5 * rtol:
            raise ArithmeticError("large residual")
        return x, n, float(rel)


def chain_gap(f, m):
    # Diagonal d_i=2 M_ii dominates the exact mass after boundary elimination.
    lower = Q(0)
    for vert in (False, True):
        worst = Q(0)
        for ids, W in strips(f.g, vert):
            tot = sum(1 / c for c in W)
            a = val = 0
            for i, c in zip(ids, W):
                a += 1 / c
                val += Q(2 * m[i, i], f.unit) * a * (tot - a) / tot
            worst = max(worst, val)
        lower += 1 / worst
    return lower
