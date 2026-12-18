# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Period 5 and 6 modes. Exact residue rank and integer checks on the shifted pencil."""

import csv

import flint
import numpy as np
from p1 import nodes
from scipy import linalg as la
from scipy import sparse as sp
from structure import operators


def test(n):
    L, G = operators(n)
    H = -2 * L[0] + 6 * L[1] + 6 * L[2]
    A = H - 2 * G
    assert (A - (8 * (L[1] + L[2]) - 24 * sp.eye(G.shape[0]))).nnz == 0
    basis = []
    for k, u, v in [
        (5, [0, 1, 0, 0, 1, 0, -1, 0, 0, -1], [0, 0, 1, 1, 0, 0, 0, -1, -1, 0]),
        (6, [0, 1, 1, 0, -1, -1], [0, 1, 0, -1]),
    ]:
        if n % k:
            continue
        x = np.array(
            [
                u[i % len(u)] * v[(i + j) % len(v)] - u[(i + j) % len(u)] * v[i % len(v)]
                for i, j in nodes(n)
            ],
            dtype=np.int64,
        )
        assert np.max(abs(A @ x)) == 0 and x[0] != 0
        basis.append(x)
    if len(basis) == 2:
        assert abs(basis[0][0] * basis[1][3] - basis[0][3] * basis[1][0]) == 1
    p = 1000003
    m = flint.nmod_mat(A.toarray().tolist(), p)
    nullity = m.nrows() - m.rank()
    assert nullity == len(basis)
    c = np.cos(np.pi * np.arange(1, n) / n)
    y = (c[:, None] + c[None, :])[np.triu_indices(n - 1, 1)]
    neg = int(np.sum(y > 0.5 + 1.0e-9))
    assert int(np.sum(abs(y - 0.5) < 1.0e-9)) == nullity
    if n <= 16:
        spec = la.eigvalsh(A.toarray())
        assert np.sum(spec < -1e-8) == neg and np.sum(abs(spec) < 1e-8) == nullity
    return [n, m.nrows(), 24 * n * n, len(basis), p, nullity, neg]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    with open("data/resonance.csv", "w") as f:
        w = csv.writer(f)
        w.writerow(
            [
                "n",
                "N",
                "target",
                "independent_integer_vectors",
                "prime",
                "nullity_mod_p",
                "count_below_float",
            ]
        )
        for n in [*range(3, 34), 36, 40, 45, 60]:
            row = test(n)
            w.writerow(row)
            if row[3]:
                print(row)
