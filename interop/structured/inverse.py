# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Reconstruct the unordered triangle from full discrete P1 spectra. All eigenvalues are needed."""

import csv

import flint
import numpy as np
from p1 import EXAMPLES, matrices
from scipy import linalg as la
from structure import operators


def coefficients(n):
    L, G = operators(n)
    X = [la.solve(G.toarray(), Z.toarray(), assume_a="pos") for Z in L]
    Y = sum(X)
    V = X[0] + X[1] - 2 * X[2]
    tr = lambda A, B: float(np.sum(A * B.T))
    V2 = V @ V
    return np.trace(Y), tr(Y, Y), tr(V, V), tr(Y @ Y, Y), tr(Y, V2), tr(V2, V)


def recover(n, spectrum):
    """Input uses the unscaled physical eigenvalues."""
    values = np.array(spectrum, dtype=float) / (12 * n * n)
    if len(values) != (n - 1) * (n - 2) // 2 or n < 4:
        raise ValueError("need full spectrum, n >= 4")
    t1, t2, f2, t3, h3, f3 = coefficients(n)
    rho = np.sum(values) / t1
    q = 6 * (np.sum(values**2) - rho**2 * t2) / f2
    r = -2 * (np.sum(values**3) - rho**3 * t3 - 3 * rho * h3 * q / 6) / f3
    d = np.roots([1.0, 0.0, -q / 2, -r])
    if max(abs(d.imag)) > 1e-5:
        raise ArithmeticError("poorly resolved or inconsistent spectrum")
    w = np.sort(d.real + rho)
    s2 = w[0] * w[1] + w[1] * w[2] + w[2] * w[0]
    return np.sort(np.sqrt((sum(w) - w) / s2))


def modular_check(record):
    p = int(record["p"])
    n = int(record["n"])
    if not flint.fmpz(p).is_prime() or not 0 < int(record["c0"]) < p:
        raise ValueError("invalid modulus")
    if (
        (3 * int(record["c3"]) * pow(int(record["c0"]), -1, p)) % p
        != int(record["trace_cube_mod_p"])
        or int(record["c3"]) == 0
        or int(record["c1"])
    ):
        raise ValueError("failed coefficient")
    if n <= 26 or n == 32:
        L, G = operators(n)

        def mat(A):
            return flint.nmod_mat(A.toarray().tolist(), p)

        a = mat(G)
        V = a.inv() * mat(L[0] + L[1] - 2 * L[2])
        cube = V * V * V
        tr = sum(int(cube[i, i]) for i in range(cube.nrows())) % p
        assert tr == int(record["trace_cube_mod_p"]) and int(a.det()) == int(record["c0"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    rows = list(csv.DictReader(open("data/trace3.csv")))
    assert [int(x["n"]) for x in rows] == [*range(4, 129), 256, 512]
    for r in rows:
        modular_check(r)
    print(
        len(rows),
        "modular certificates. Independently checked by dense finite-field inverse for 4–26,32.",
    )
    with open("data/inverse.csv", "w") as f:
        csvout = csv.writer(f)
        csvout.writerow(
            ["case", "n", "ratio_to_reference", "side_1", "side_2", "side_3", "max_error"]
        )
        for name in ["acute", "obtuse", "right", "thin"]:
            T = EXAMPLES[name]
            expected = np.sort(
                [1.0, np.hypot(float(T.a), float(T.b)), np.hypot(float(1 - T.a), float(T.b))]
            )
            for n in [4, 8, 16, 24]:
                K, M = matrices(T, n)
                vals = la.eigvalsh(K.toarray(), M.toarray())
                sides = recover(n, vals)
                err = max(abs(sides - expected))
                print(name, n, sides, err, flush=True)
                assert err < 2e-5
                csvout.writerow([name, n, vals[-1] / vals[0], *sides, err])
