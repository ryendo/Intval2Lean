# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Exact algebraic error bounds for weighted difference least squares on grounded graphs.
An oriented edge (i,j,w) observes x_i - x_j, with x_N fixed to zero.
Every tree balances the same residual. Optimizing the mixture uses a small Gram matrix.
"""

if not __debug__:
    raise RuntimeError("assertions must be enabled")

from fractions import Fraction as Q
from math import lcm

import numpy as np
from flint import fmpq_mat
from scipy import sparse as sp
from scipy.sparse import linalg as sla
from solve_bench import write


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


class Graph:
    def __init__(self, N, edges):
        if type(N) != int or N < 1:
            raise ValueError("positive number of unknowns required")
        self.N = N
        self.edges = tuple(edges)
        if not all(
            len(t) == 3
            and all(type(k) == int for k in t)
            and 0 <= t[0] <= N
            and 0 <= t[1] <= N
            and t[2] > 0
            and t[0] != t[1]
            for t in self.edges
        ):
            raise ValueError("positive integer weights; distinct endpoints from 0 to N")
        self.D = lcm(*(w for i, j, w in self.edges))
        self.inv = [self.D // w for i, j, w in self.edges]
        self.trees = []
        self.add_tree(sorted(range(len(self.edges)), key=lambda i: -self.edges[i][2]))

    def add_tree(self, order):
        order = list(order)
        if sorted(order) != list(range(len(self.edges))):
            raise ValueError("expected a permutation of the edge indices")
        n = self.N
        parent = list(range(n + 1))

        def root(i):
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i

        tree = [[] for _ in parent]
        for e in order:
            i, j, w = self.edges[e]
            a, b = root(i), root(j)
            if a != b:
                parent[a] = b
                tree[i].append((j, e, -1))
                tree[j].append((i, e, 1))
        prev = [-1] * (n + 1)
        nodes = [n]
        arcs = []
        for p in nodes:
            for i, e, sign in tree[p]:
                if i == prev[p]:
                    continue
                prev[i] = p
                nodes.append(i)
                arcs.append((i, p, e, sign))
        if len(arcs) != n:
            raise ValueError("graph is not connected to ground")
        self.trees.append(arcs[::-1])

    def current(self, x):
        X = x + [0]
        return [w * (X[i] - X[j]) for i, j, w in self.edges]

    def div(self, f):
        y = [0] * (self.N + 1)
        for t, (i, j, w) in zip(f, self.edges, strict=True):
            y[i] += t
            y[j] -= t
        return y[:-1]

    def normal(self, x):
        return self.div(self.current(x))

    def load(self, z):
        return self.div([w * t for (i, j, w), t in zip(self.edges, z, strict=True)])

    def flow(self, arcs, r):
        b = r + [0]
        f = [0] * len(self.edges)
        for i, p, e, sign in arcs:
            f[e] = b[i] * sign
            b[p] += b[i]
        if self.div(f) != r:
            raise ArithmeticError("bad divergence")
        return f

    def bounds(self, r, y=None):
        return self._optimize(r, y)[0]

    def _optimize(self, r, y):
        if y is None:
            y = [0] * self.N
        if len(r) != self.N or len(y) != self.N or not all(type(t) == int for t in r + y):
            raise ValueError("integers required")
        q = self.current(y)
        rem = [a - b for a, b in zip(r, self.div(q))]
        lo = Q(2 * dot(r, y) - dot(self.normal(y), y))
        step = Q(dot(rem, rem), dot(rem, self.normal(rem))) if any(rem) else Q(0)
        lo += step * dot(rem, rem)
        correction = [v + step * t for v, t in zip(y, rem, strict=True)]
        if lo < 0:
            lo = Q(0)
            correction = [0] * self.N

        def norm(u, v):
            return sum(a * b * d for a, b, d in zip(u, v, self.inv))

        # All currents below have divergence r. Optimize over an affine span.
        flows = [[i + j for i, j in zip(q, self.flow(tree, rem))] for tree in self.trees]
        origin = flows[0]
        diffs = []
        G = []
        for t in flows[1:]:
            z = [a - b for a, b in zip(t, origin)]
            c = [norm(v, z) for v in diffs]
            g = [a + [b] for a, b in zip(G, c)] + [c + [norm(z, z)]]
            if fmpq_mat(g).det() != 0:
                G = g
                diffs.append(z)
        primal = Q(norm(origin, origin), self.D)
        opt = primal
        current = origin
        if G:
            b = fmpq_mat([[norm(z, origin)] for z in diffs])
            c = fmpq_mat(G).solve(b)
            opt -= Q(str((b.transpose() * c)[0, 0])) / self.D
            coefs = [Q(str(c[j, 0])) for j in range(len(G))]
            current = [u - dot(coefs, col) for u, col in zip(origin, zip(*diffs), strict=True)]
            if self.div(current) != r or Q(norm(current, current), self.D) != opt:
                raise ArithmeticError("invalid affine combination")
        best = min(Q(norm(v, v), self.D) for v in flows)
        if not 0 <= lo <= opt <= best <= primal:
            raise ArithmeticError("inconsistent dual bounds")
        return (lo, opt, best, primal, len(G)), correction, current

    def witness(self, obs, x, q, y=None):
        """Observations are integers. The point and optional correction have denominator q."""
        if (
            type(q) != int
            or q <= 0
            or len(x) != self.N
            or len(obs) != len(self.edges)
            or not all(type(v) == int for v in [*obs, *x])
        ):
            raise ValueError("invalid observations, point or scale")
        r = [q * a - b for a, b in zip(self.load(obs), self.normal(x), strict=True)]
        (lo, hi, *_), correction, current = self._optimize(r, y)
        trial = [Q(a + b, q) for a, b in zip(x, correction, strict=True)] + [Q(0)]
        flow = [
            Q(a + b - q * w * z, q)
            for a, b, (_, _, w), z in zip(self.current(x), current, self.edges, obs, strict=True)
        ]
        if any(self.div(flow)):
            raise ArithmeticError("unbalanced witness")
        return dict(trial=trial, flow=flow, lower=lo / q**2, upper=hi / q**2)

    def write_witness(self, path, obs, x, q, y=None):
        """Only rationals cross this boundary. No Python or Julia expressions."""
        import json

        data = self.witness(obs, x, q, y)
        with open(path, "x") as out:
            for key, value in data.items():
                strings = list(map(str, value)) if isinstance(value, list) else str(value)
                print(key, "=", json.dumps(strings), file=out)

    def sparse(self):
        I = []
        J = []
        V = []
        for i, j, w in self.edges:
            for a, b, c in [(i, i, w), (j, j, w), (i, j, -w), (j, i, -w)]:
                if a < self.N and b < self.N:
                    I.append(a)
                    J.append(b)
                    V.append(c)
        return sp.csr_matrix((np.array(V, float), (I, J)), shape=(self.N, self.N))


def demo(n=8):
    N = n * n
    rng = np.random.default_rng(650)
    edges = []
    for i in range(N):
        for j in ([i + 1] if i % n < n - 1 else [N]) + ([i + n] if i < N - n else []):
            edges.append((i, j, int(rng.integers(1, 7))))
    for i in range(n):
        a, b = rng.choice(N, 2, replace=False)
        edges.append((int(a), int(b), int(rng.integers(1, 7))))
    graph = Graph(N, edges)
    obs = rng.integers(-100, 101, len(edges)).tolist()
    load = graph.load(obs)
    A = graph.sparse()
    x = np.rint(sla.spsolve(A, load) * 1024).astype(int).tolist()
    r = [1024 * a - b for a, b in zip(load, graph.normal(x))]
    y, info = sla.cg(A, np.array(r, float), rtol=1.0e-3, maxiter=12)
    # A truncated solve is allowed: only the integer vector enters the proof.
    z = np.rint(y * 2**26).astype(int).tolist()
    exact = None
    if n == 8:
        a = fmpq_mat(A.toarray().astype(int).tolist())
        v = fmpq_mat([[t] for t in r])
        exact = Q(str((v.transpose() * a.solve(v))[0, 0]))
    for m in [1, 4, 8, 16]:
        while len(graph.trees) < m:
            graph.add_tree(rng.permutation(len(edges)))
        l, h, best, first, rank = graph.bounds(r)
        L, H, _, _, _ = graph.bounds([t * 2**26 for t in r], z)
        L /= 2**52
        H /= 2**52
        if exact is not None:
            assert l <= exact <= h and L <= exact <= H
        yield dict(
            N=N,
            edges=len(edges),
            trees=m,
            rank=rank,
            first=float(first / 1024**2),
            best=float(best / 1024**2),
            mixed=float(h / 1024**2),
            mixed_gain=float(best / h),
            corrected_lo=str(L / 1024**2),
            corrected_hi=str(H / 1024**2),
            cert_gain=float(h / H),
            exact=str(exact / 1024**2) if exact is not None else "",
        )


if __name__ == "__main__":
    write((row for n in [8, 24] for row in demo(n)), "graph")
