# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Independent checks on integer assembly, interval intersections and mesh export."""

import csv
import json
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
from design import koba, variants
from make_mesh import choose
from scipy import linalg as la


def tables():
    for name in ("acute", "obtuse", "thin"):
        rows = list(csv.DictReader(open(f"data/mesh_{name}.csv")))
        for N in (36, 1225):
            for j in (1, 2, 3):
                r = [p for p in rows if int(p["N"]) == N and int(p["j"]) == j]
                assert len(r) == 4
                for p in r:
                    assert (
                        int(p["il"]) == j - 1
                        and int(p["iu"]) == j
                        and int(p["flips"]) == p["mask"].count("1")
                    )
                    t = Q(p["disc_lo"])
                    assert t / (1 + Q(p["C_squared"]) * t) == Q(p["cont_lo"])
                    assert 0 < Q(p["disc_hi"]) - t <= Q(1, 10**7)
                l = max(Q(p["cont_lo"]) for p in r[1:])
                u = min(Q(p["cont_hi"]) for p in r[1:])
                a, b = Q(r[0]["cont_lo"]), Q(r[0]["cont_hi"])
                assert max(l, a) < min(u, b)
                if name != "thin" and Path("data/ref_" + name + ".json").exists():
                    x, y = map(Q, json.load(open("data/ref_" + name + ".json"))[j - 1])
                    assert max(l, a) < x < y < min(u, b)
                if N == 1225:
                    print(
                        name,
                        j,
                        *(
                            round(float(v), 9)
                            for v in [a, b, b - a, l, u, u - l, (b - a) / (u - l)]
                        ),
                    )
        if name != "thin":
            for p in csv.DictReader(open("data/" + name + ".csv")):
                j = int(p["j"])
                assert (
                    int(p["negativeL"]) == j - 1
                    and int(p["negativeU"]) == j
                    and int(p["U"]) - int(p["L"]) == 4
                )
                if p["n"] in ("4", "6"):
                    s = Path("examples/" + name + p["n"] + ".lean").read_text()
                    assert (
                        f"({p['L']}:ℝ)/{p['S']} ≤ eig m {j} ∧ eig m {j} ≤ ({p['U']}:ℝ)/{p['S']}"
                        in s
                    )


def check(G, f):
    K, M = G.assemble(f)
    A, B = G.to_sparse(K), G.to_sparse(M)
    P = np.zeros(A.shape)
    R = P.copy()
    for t in G.triangles(f):
        v = np.array(t, dtype=float) * np.sqrt(float(G.scale)) / G.den
        area = abs(la.det(v[1:] - v[0])) / 2
        grad = la.inv(np.column_stack((np.ones(3), v)))[1:]
        assert koba(*t) * G.scale / G.den**2 <= G.q
        for i, p in enumerate(t):
            for j, q in enumerate(t):
                if p in G.ids and q in G.ids:
                    x, y = G.ids[p], G.ids[q]
                    P[x, y] += area * (grad[:, i] @ grad[:, j])
                    R[x, y] += area * (1 + int(i == j)) / 12
    assert abs(A.toarray() - P).max() < 1e-12 and abs(B.toarray() - R).max() < 1e-12
    vals = la.eigvalsh(P, R)
    for j, z in enumerate(vals[:3], 1):
        l, h, *_ = G.bound(K, M, z, j)
        assert float(l) <= z <= float(h)


def exports():
    for d in Path("meshes").glob("*/*.json"):
        if d.name == "intervals.json":
            continue
        p = json.loads(d.read_text())
        xy = [(Q(x), Q(y)) for x, y in p["points"]]
        edges = defaultdict(int)
        for a, b, c in p["triangles_1_based"]:
            u, v, w = [xy[i - 1] for i in (a, b, c)]
            assert (v[0] - u[0]) * (w[1] - u[1]) > (v[1] - u[1]) * (w[0] - u[0])
            for i, j in [(a, b), (b, c), (c, a)]:
                edges[min(i, j), max(i, j)] += 1
        assert set(edges.values()) == {1, 2}
        assert {i for e, k in edges.items() if k == 1 for i in e} == set(p["boundary_1_based"])
        assert len(p["interior_1_based"]) == p["N"]
        assert len(xy) - len(edges) + len(p["triangles_1_based"]) == 1
        assert d.with_suffix(".msh").read_text().strip().endswith("$EndElements")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for pts in [
        [(0, 0), (1, 0), (0.3, 0.26)],
        [(9, 1), (3, -1), (5, 2)],
        [(0, 0), (1, 1), (-1, 1)],
    ]:
        grids, xy = choose(pts, 36)
        for g in grids:
            for kind, K, M, v, f in variants(g):
                check(g, f)
    tables()
    exports()
    print("all tests passed")
