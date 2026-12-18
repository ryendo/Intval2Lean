# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Single local correction per rectangle. Exact integer checks of the three upper bounds."""

import csv
import sys
from fractions import Fraction as Q
from math import ceil

import numpy as np
from design import Grid, variants
from flint import fmpz_mat
from p1 import EXAMPLES
from scipy import linalg as la


def submat(g, f):
    I = []
    J = []
    K = []
    M = []
    for l, ((a, b, c, d), flag) in enumerate(zip(g.squares, f)):
        w = abs(b[0] - a[0])
        h = abs(c[1] - a[1])
        s = 2 * g.mul
        e = Q(w * w + h * h, 2 * w * h) * s
        m = Q(h * w, 48 * g.den**2) * g.scale * s
        assert e.denominator == m.denominator == 1
        k = g.N + l
        for p, pos in ((a, flag), (b, not flag), (c, not flag), (d, flag)):
            if p in g.ids:
                I.append(g.ids[p])
                J.append(k)
                K.append(int(e) * (1 if pos else -1))
                M.append(int(m) * (5 if pos else 1))
        I.append(k)
        J.append(k)
        K.append(int(e) * 4)
        M.append(int(m) * 6)
    return list(zip(I, J, K, M))


def gram(X, entries):
    d = len(X[0])
    Y = [[0] * d for _ in X]
    for i, j, t in entries:
        for p in range(d):
            Y[i][p] += t * X[j][p]
            if i != j:
                Y[j][p] += t * X[i][p]
    return [[sum(x[i] * y[j] for x, y in zip(X, Y)) for i in range(d)] for j in range(d)]


def upper(K, M):
    vals = la.eigvalsh(np.array(K, float), np.array(M, float))
    Z = 10**9
    for s in (4, 100, 10000, 1000000):
        nums = [ceil(x * Z) + s for x in vals]
        for j, p in enumerate(nums, 1):
            # For higher indices test on the first j corrected trial vectors.
            a = fmpz_mat([[p * M[r][c] - Z * K[r][c] for c in range(j)] for r in range(j)])
            if not all(
                fmpz_mat([row[:i] for row in a.tolist()[:i]]).det() > 0 for i in range(1, j + 1)
            ):
                break
        else:
            return [Q(p, Z) for p in nums]
    # Eigenvectors can mix after correction. Use an integer change of basis in dimension three.
    _, P = la.eigh(np.array(K, float), np.array(M, float))
    V = [[round(y * 10**14) for y in row] for row in (P / np.max(abs(P)))]

    def transform(A):
        W = fmpz_mat(V)
        return (W.transpose() * fmpz_mat(A) * W).tolist()

    A = transform(K)
    B = transform(M)
    for s in (4, 100, 10000, 1000000):
        nums = [ceil(x * Z) + s for x in vals]
        ok = all(
            fmpz_mat([[p * B[r][c] - Z * A[r][c] for c in range(i)] for r in range(i)]).det() > 0
            for j, p in enumerate(nums, 1)
            for i in range(1, j + 1)
        )
        if ok:
            return [Q(p, Z) for p in nums]
    raise ArithmeticError("failed integer Ritz upper test")


def improve(g, K, M, f):
    v, x = g.solve(K, M)
    entries = submat(g, f)
    k0 = [(i, j, 2 * a) for (i, j), a in K.items()] + [(i, j, a) for i, j, a, b in entries]
    m0 = [(i, j, 2 * b) for (i, j), b in M.items()] + [(i, j, b) for i, j, a, b in entries]
    residual = np.zeros((len(f), 3))
    E = np.zeros(len(f))
    for i, j, k, m in entries:
        if i == j:
            E[j - g.N] = k / (2 * g.mul)
        else:
            residual[j - g.N] += (v * m - k) * x[i] / (2 * g.mul)
    score = residual**2 / E[:, None]
    order = np.argsort(-score[:, 0])
    for cnt in [0, ceil(len(f) / 10), len(f)]:
        z = np.zeros_like(score)
        ix = order[:cnt]
        z[ix] = residual[ix] / E[ix, None]
        U = np.vstack((x, z))
        X = [[round(a * 2**36) for a in y] for y in U]
        A = gram(X, k0)
        B = gram(X, m0)
        assert all(fmpz_mat([row[:i] for row in B[:i]]).det() > 0 for i in range(1, 4))
        yield cnt, score[ix, :].sum(axis=0), upper(A, B), score


def run(name):
    T = EXAMPLES[name]
    rows = []
    g = Grid(T, 36, True)
    for kind, K, M, v, f in variants(g):
        for cnt, L, U, s in improve(g, K, M, f):
            for j in range(3):
                rows.append(
                    dict(
                        case=name,
                        kind=kind,
                        N=g.N,
                        extra=cnt,
                        j=j + 1,
                        projected_residual_sq=L[j],
                        upper=str(U[j]),
                        upper_dec=float(U[j]),
                    )
                )
            print(name, kind, cnt, L[0], float(U[0]), flush=True)
        if kind == "large_mass":
            with open(f"data/residual_{name}.csv", "w") as out:
                w = csv.writer(out)
                w.writerow(["x", "y", "width", "height", "eta_sq_1", "eta_sq_2", "eta_sq_3"])
                for (a, b, c, d), t in zip(g.squares, s):
                    w.writerow(
                        [
                            min(a[0], d[0]) / g.den,
                            a[1] / g.den,
                            abs(a[0] - d[0]) / g.den,
                            (d[1] - a[1]) / g.den,
                            *t,
                        ]
                    )
    with open(f"data/bubble_{name}.csv", "w") as out:
        w = csv.DictWriter(out, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    run(sys.argv[1])
