# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Full, zero-trace, continuous piecewise-linear eigenproblem on uniform triangular meshes."""

import itertools
from dataclasses import dataclass
from fractions import Fraction as Q
from math import lcm

import numpy as np
from scipy import linalg as la
from scipy import sparse as sp
from scipy.fft import dstn
from scipy.sparse import linalg as sla


@dataclass(frozen=True)
class Shape:
    a: Q
    b: Q
    scale: Q = Q(1)  # squared physical base length

    def __post_init__(self):
        if self.b <= 0 or self.scale <= 0:
            raise ValueError("degenerate triangle")

    def ints(self):
        d = lcm(self.a.denominator, self.b.denominator)
        return int(self.a * d), int(self.b * d), d

    def weights(self):
        A, B, D = self.ints()
        return (A * A + B * B - A * D, D * (D - A), A * D)

    def quality(self):
        # Ratio of the two generalized energies against five-point K0.
        a, b = float(self.a), float(self.b)
        hi = la.eigvalsh([[a * a + b * b, -a], [-a, 1.0]])[-1]
        return hi * hi / (b * b)


def from_vertices(pts, optimize=True):
    v = [tuple(Q(str(t)) for t in p) for p in pts]
    if len(v) != 3 or any(len(p) != 2 for p in v):
        raise ValueError("three vertex pairs required")

    def shape(perm):
        o, p, q = (v[t] for t in perm)
        x, y = p[0] - o[0], p[1] - o[1]
        u, w = q[0] - o[0], q[1] - o[1]
        z = x * x + y * y
        if x * w == y * u:
            raise ValueError("collinear vertices")
        return Shape((x * u + y * w) / z, abs(x * w - y * u) / z, z)

    if not optimize:
        return shape((0, 1, 2)), (0, 1, 2)
    # Put reference right angle at the largest physical angle.
    shapes = [(shape(p), p) for p in itertools.permutations(range(3))]
    return min(shapes, key=lambda s: (1 + s[0].a ** 2 + s[0].b ** 2) / s[0].b)


EXAMPLES = {
    "acute": Shape(Q(35, 100), Q(86, 100)),
    "obtuse": Shape(Q(30, 100), Q(26, 100)),
    "right": Shape(Q(0), Q(1)),
    "thin": Shape(Q(35, 100), Q(1, 10)),
}


def nodes(n):
    if n < 3:
        raise ValueError("the mesh needs at least one free node")
    return [(i, s - i) for s in range(2, n) for i in range(1, s)]


def triangles(n):
    for i in range(n):
        for j in range(n - i):
            yield ((i, j), (i + 1, j), (i, j + 1))
            if i + j + 1 < n:
                yield ((i + 1, j + 1), (i, j + 1), (i + 1, j))


def local(T, n):
    """Independent P1 assembly in physical coordinates from the affine nodal equations."""
    index = {p: i for i, p in enumerate(nodes(n))}
    G = np.sqrt(float(T.scale)) / n * np.array([[1.0, 0.0], [float(T.a), float(T.b)]])
    I, J, V, W = [], [], [], []
    for tri in triangles(n):
        v = np.array(tri) @ G
        area = abs(la.det(v[1:] - v[0])) / 2
        grad = la.inv(np.column_stack((np.ones(3), v)))[1:]
        K = area * grad.T @ grad
        M = (np.ones((3, 3)) + np.eye(3)) * (area / 12)
        for i, p in enumerate(tri):
            for j, q in enumerate(tri):
                if p in index and q in index:
                    I.append(index[p])
                    J.append(index[q])
                    V.append(K[i, j])
                    W.append(M[i, j])
    return tuple(sp.coo_matrix((w, (I, J)), shape=(len(index),) * 2).tocsr() for w in (V, W))


DIRS = ((1, 0), (0, 1), (1, -1))


def adjacency(n):
    # Offsets in each triangular row. No point dictionary.
    ii, jj = np.array(nodes(n), dtype=np.int64).T
    for u, v in DIRS:
        a, b = ii + u, jj + v
        ok = (a > 0) & (b > 0) & (a + b < n)
        r = np.nonzero(ok)[0]
        c = ((a + b - 2) * (a + b - 1) // 2 + a - 1)[ok]
        yield r, c


def matrices(T, n, lumped=False):
    """Stencil, scaled to give the physical stiffness and mass."""
    N = (n - 1) * (n - 2) // 2
    A, B, D = T.ints()
    w = T.weights()
    r = [np.arange(N)]
    c = [r[0]]
    va = [np.full(N, 2 * sum(w) / (B * D))]
    vm = [np.full(N, float(T.b * T.scale) / (n * n) * (1 if lumped else 0.5))]
    for (i, j), t in zip(adjacency(n), w):
        r.extend((i, j))
        c.extend((j, i))
        va.extend([np.full(len(i), -t / (B * D))] * 2)
        vm.extend([np.full(len(i), float(T.b * T.scale) / (12 * n * n) if not lumped else 0.0)] * 2)
    ind = (np.concatenate(r), np.concatenate(c))
    K, M = (sp.coo_matrix((np.concatenate(z), ind), shape=(N, N)).tocsr() for z in (va, vm))
    K.eliminate_zeros()
    M.eliminate_zeros()
    return K, M


def small(T, n):
    K, M = local(T, n)
    return la.eigh(K.toarray(), M.toarray())


def direct(T, n, k=3, lumped=False):
    K, M = matrices(T, n, lumped)
    if K.shape[0] <= k:
        return la.eigh(K.toarray(), M.toarray())
    v = np.cos(np.arange(K.shape[0]) * 1.001)
    vals, X = sla.eigsh(K, M=M, k=k, sigma=0.0, which="LM", v0=v, tol=2e-13)
    return vals, X


class MatrixFree:
    """Operators scaled by the scalar inverse of the row-sum lumped mass."""

    def __init__(self, T, n):
        self.T = T
        self.n = n
        u, v = np.tril_indices(n - 2)
        self.i, self.j = v + 1, u - v + 1
        self.N = len(u)
        self.scale = float(n * n / T.scale) / T.ints()[1] ** 2
        self.w = np.array(T.weights(), dtype=float) * self.scale
        a = 4 * np.sin(np.pi * np.arange(1, n) / (2 * n)) ** 2
        self.denom = a[:, None] + a[None, :]
        self.K = self.operator(lambda x: self.apply(x, 2 * sum(self.w), -self.w))
        self.M = self.operator(lambda x: self.apply(x, 0.5, [1 / 12] * 3))
        self.P = self.operator(self.inv)

    def operator(self, f):
        def call(x):
            return f(x.reshape(self.N, -1)).reshape(x.shape)

        return sla.LinearOperator(
            (self.N, self.N), matvec=call, matmat=call, rmatvec=call, dtype=np.float64
        )

    def apply(self, X, d, w):
        # Vectorize over the block and the spatial indices, keeping zero ghost values.
        n, i, j = self.n, self.i, self.j
        U = np.zeros((n + 1, n + 1, X.shape[1]))
        U[i, j] = X
        V = d * X
        for (p, q), t in zip(DIRS, w):
            if t != 0:
                V += t * (U[i + p, j + q] + U[i - p, j - q])
        return V

    def inv(self, X):
        # Reflect oddly across i+j=n, solve on the square, restrict.
        n = self.n
        i, j = self.i - 1, self.j - 1
        U = np.zeros((n - 1, n - 1, X.shape[1]))
        U[i, j] = X
        U[n - 2 - j, n - 2 - i] = -X

        def sine(U):
            return dstn(U, type=1, axes=(0, 1), norm="ortho", workers=1)

        return sine(sine(U) / self.denom[:, :, None])[i, j]

    def eigen(self, k=3, seed=731, tol=1e-6, block=5, maxiter=150):
        import warnings

        X = np.random.default_rng(seed).standard_normal((self.N, block))
        with warnings.catch_warnings(record=True) as notes:
            warnings.simplefilter("always")
            w, V, h = sla.lobpcg(
                self.K,
                X,
                B=self.M,
                M=self.P,
                largest=False,
                tol=tol,
                maxiter=maxiter,
                retResidualNormsHistory=True,
            )
        err = np.linalg.norm(self.K @ V - self.M @ V * w, axis=0)
        return w[:k], V[:, :k], err[:k], len(h) - 2, len(notes)
