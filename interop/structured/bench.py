# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Matched rhs and initial subspaces for permutation-invariant comparisons."""

import csv
import time

import numpy as np
from inertia import counts
from p1 import EXAMPLES, MatrixFree, direct, from_vertices, matrices, nodes
from scipy.sparse import linalg as sla


def rel(A, x, b):
    return np.linalg.norm(A @ x - b) / np.linalg.norm(b)


def solve(A, b, P=None):
    iterations = []
    t = time.perf_counter()
    x, info = sla.cg(
        A, b, M=P, rtol=1e-9, atol=0, maxiter=5000, callback=lambda x: iterations.append(1)
    )
    dt = time.perf_counter() - t
    residual = rel(A, x, b)
    assert info == 0 and residual < 1.05e-9
    return len(iterations), residual, dt


def reordering(n, perm):
    # New i,j are old barycentric coordinates perm[1],perm[2].
    orig = nodes(n)
    k = {p: i for i, p in enumerate(orig)}
    order = np.empty(len(orig), dtype=int)
    for l, (i, j) in enumerate(orig):
        b = (n - i - j, i, j)
        order[k[b[perm[1]], b[perm[2]]]] = l
    return order


def test(name, n):
    T = EXAMPLES[name]
    R, perm = from_vertices([[0, 0], [1, 0], [T.a, T.b]])
    order = reordering(n, perm)
    op = MatrixFree(T, n)
    alt = MatrixFree(R, n)
    K, M = matrices(T, n)
    N = op.N
    b = np.random.default_rng(1099).standard_normal(N)
    s = float(T.b * T.scale) / (n * n)
    assert rel(op.K, b, K @ b / s) < 1e-12
    assert rel(op.M, b, M @ b / s) < 1e-12
    assert rel(alt.K, b[order], (K @ b)[order] / s) < 1e-12
    assert rel(alt.M, b[order], (M @ b)[order] / s) < 1e-12
    I = solve(op.K, b)
    P = solve(op.K, b, op.P)
    B = solve(alt.K, b[order], alt.P)
    print(name, n, "cg", I[0], P[0], B[0], "κ bounds", T.quality(), R.quality(), flush=True)
    return dict(
        case=name,
        n=n,
        N=N,
        initial_bound=T.quality(),
        best_bound=R.quality(),
        origin=perm[0],
        plain=I[0],
        pcg=P[0],
        best=B[0],
        plain_res=I[1],
        pcg_res=P[1],
        best_res=B[1],
        plain_sec=I[2],
        pcg_sec=P[2],
        best_sec=B[2],
    )


def eigen(name, n):
    T = EXAMPLES[name]
    R, perm = from_vertices([[0, 0], [1, 0], [T.a, T.b]])
    start = time.perf_counter()
    op = MatrixFree(R, n)
    w, V, res, it, warns = op.eigen()
    t1 = time.perf_counter()
    v = direct(T, n)[0]
    t2 = time.perf_counter()
    err = max(abs(w - v))
    assert max(res) < 1.5e-6 and err < 2e-7
    print(name, n, "lobpcg", it, "max raw residual", max(res), "discrepancy", err, flush=True)
    return dict(
        case=name,
        n=n,
        N=op.N,
        it=it,
        warnings=warns,
        max_res=max(res),
        delta=err,
        lambda1=w[0],
        lambda2=w[1],
        lambda3=w[2],
        iter_sec=t1 - start,
        direct_sec=t2 - t1,
    )


def ordering(n):
    T = EXAMPLES["acute"]
    a, b = [counts(n, T, 0, 1, nd=z, symbolic=True) for z in (False, True)]
    return dict(
        n=n,
        N=len(nodes(n)),
        lex_fill=a[1],
        nd_fill=b[1],
        lex_update=a[2],
        nd_update=b[2],
        lex_front=a[3],
        nd_front=b[3],
    )


def table(name, rows):
    with open("data/" + name + ".csv", "w") as f:
        w = None
        for row in rows:
            if not w:
                w = csv.DictWriter(f, fieldnames=list(row))
                w.writeheader()
            w.writerow(row)
            f.flush()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("do not disable assertions")
    table("iterations", (test(k, n) for k in EXAMPLES for n in (16, 32, 64, 128)))
    table("solvers", (eigen(k, n) for k in ["acute", "obtuse"] for n in (32, 64, 128, 256)))
    table("ordering", (ordering(n) for n in (8, 16, 32, 64, 128)))
