# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Integer checks for the commutator, inertia and the cubic trace coefficient."""

import csv

import numpy as np
from flint import fmpz_mat
from p1 import adjacency, nodes
from scipy import sparse as sp


def operators(n):
    N = len(nodes(n))
    I = sp.eye(N, dtype=np.int64, format="csr")
    A = []
    for i, j in adjacency(n):
        U = sp.csr_matrix((np.ones(len(i), np.int64), (i, j)), shape=(N, N))
        A.append(U + U.T)
    return [2 * I - X for X in A], 6 * I + sum(A)


def boundary(n, w):
    I = {p: i for i, p in enumerate(nodes(n))}
    m = n - 3
    paths = [
        [(1 + k, n - 2 - k) for k in range(m + 1)],
        [(n - 2 - k, 1) for k in range(m + 1)],
        [(1, 1 + k) for k in range(m + 1)],
    ]
    rr, cc, v = [], [], []
    for j, path in enumerate(paths):
        for p, q in zip(path, path[1:]):
            rr.append(I[p])
            cc.append(I[q])
            v.append(w[j] - w[(j + 1) % 3])
    A = sp.csr_matrix((np.array(v, np.int64), (rr, cc)), shape=(len(I),) * 2)
    return A - A.T


def rank_formula(n, w):
    m = n - 3
    return {1: 0, 2: 2 * m, 3: max(0, 3 * m - 1 - int(m % 2 == 0))}[len(set(w))]


def compare(n, w, exact=True):
    L, G = operators(n)
    H = sum(i * A for i, A in zip(w, L))
    C = H @ G - G @ H
    assert (C - boundary(n, w)).nnz == 0
    assert (C.multiply(C)).sum() == 2 * (n - 3) * sum((w[i] - w[i - 1]) ** 2 for i in range(3))
    rows = np.unique(C.nonzero()[0])
    rank = rank_formula(n, w)
    if exact:
        actual = fmpz_mat(C[rows, :][:, rows].toarray().tolist()).rank() if len(rows) else 0
        assert actual == rank
    return rank, C.nnz


def trace_tests(n, w):
    L, G = operators(n)
    I = sp.eye(G.shape[0], dtype=np.int64, format="csr")
    X = 2 * sum(w) * I - sum(i * A for i, A in zip(w, L))
    assert int((X @ X).diagonal().sum()) == (n - 3) * (n - 2) * sum(i * i for i in w)
    assert int((X @ X @ X).diagonal().sum()) == 6 * (n - 3) ** 2 * w[0] * w[1] * w[2]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("do not disable assertions")
    with open("data/commutator.csv", "w") as f:
        out = csv.writer(f)
        out.writerow(
            [
                "n",
                "N",
                "scalene_rank",
                "isosceles_rank",
                "equilateral_rank",
                "nzC",
                "integer_rank_check",
            ]
        )
        for n in [*range(3, 18), 24, 32, 64, 128, 256]:
            exact = n <= 32
            a, nz = compare(n, (7, 3, 5), exact)
            for w in [(0, 3, 1), (-2, 4, 7), (2, 2, 1), (1, 2, 2), (3, 1, 3), (1, 1, 1)]:
                b, _ = compare(n, w, exact)
                trace_tests(n, w)
            out.writerow([n, len(nodes(n)), a, rank_formula(n, (1, 1, 2)), b, nz, exact])
            print(n, len(nodes(n)), a, nz, flush=True)
