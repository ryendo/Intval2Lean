# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Choose or export a structured mesh for a triangle. Standard Gmsh 2.2 ASCII + exact JSON."""

import argparse
import json
from fractions import Fraction as Q
from itertools import permutations
from math import isqrt
from pathlib import Path

from design import Grid, variants
from p1 import from_vertices


def choose(vertices, limit):
    V = [tuple(Q(str(q)) for q in p) for p in vertices]
    if limit < 4:
        raise ValueError("budget >= 4")

    def length(i, j):
        return sum((a - b) ** 2 for a, b in zip(V[i], V[j]))

    a, b, c = max(permutations(range(3)), key=lambda z: length(*z[:2]))
    O, P, R = V[a], V[b], V[c]
    T, _ = from_vertices([O, P, R], False)
    e = (P[0] - O[0], P[1] - O[1])
    sign = 1 if e[0] * (R[1] - O[1]) > e[1] * (R[0] - O[0]) else -1
    v = (-sign * e[1], sign * e[0])

    def xy(g, p):
        return tuple(O[j] + (e[j] * p[0] + v[j] * p[1]) / g.den for j in range(2))

    n = (3 + isqrt(1 + 8 * limit)) // 2
    m = 1 + isqrt(limit)
    grids = [Grid(T, n, False), Grid(T, m, True)]
    assert all(g.N <= limit for g in grids)
    return grids, xy


def emit(dest, g, xy, kind, f):
    dest = Path(dest)
    dest.mkdir(parents=True, exist_ok=True)
    tri = list(g.triangles(f))
    pts = sorted({p for e in tri for p in e})
    ids = {p: i + 1 for i, p in enumerate(pts)}
    v = [xy(g, t) for t in pts]
    el = []
    for t in tri:
        a, b, c = [ids[p] for p in t]
        x, y, z = [v[j - 1] for j in (a, b, c)]
        if (y[0] - x[0]) * (z[1] - x[1]) < (y[1] - x[1]) * (z[0] - x[0]):
            b, c = c, b
        el.append((a, b, c))
    info = dict(
        N=g.N,
        n=g.n,
        C_squared=str(g.q),
        kind=kind,
        flips=sum(f),
        points=[[str(x), str(y)] for x, y in v],
        triangles_1_based=el,
        interior_1_based=[ids[p] for p in g.pts],
        boundary_1_based=[ids[p] for p in pts if p not in g.ids],
    )
    with (dest / (kind + ".json")).open("x") as h:
        json.dump(info, h, separators=(",", ":"))
    with (dest / (kind + ".msh")).open("x") as h:
        print("$MeshFormat\n2.2 0 8\n$EndMeshFormat\n$Nodes", len(pts), sep="\n", file=h)
        for i, (x, y) in enumerate(v, 1):
            print(i, format(float(x), ".17g"), format(float(y), ".17g"), 0, file=h)
        print("$EndNodes\n$Elements", len(el), sep="\n", file=h)
        for i, e in enumerate(el, 1):
            print(i, 2, 2, 1, 1, *e, file=h)
        print("$EndElements", file=h)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vertices", nargs=6, metavar="xy")
    parser.add_argument("--budget", type=int, default=36)
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument(
        "--certify",
        action="store_true",
        help="verify three inertia brackets and produce continuous bounds",
    )
    parser.add_argument(
        "--full-ldl",
        action="store_true",
        help="check both endpoints independently instead of sharing the spectral cut",
    )
    args = parser.parse_args()
    certified = []
    if not __debug__:
        raise RuntimeError("assertions required")
    grids, xy = choose(list(zip(args.vertices[::2], args.vertices[1::2])), args.budget)
    best = min(grids, key=lambda g: g.q)
    for g in grids:
        print(
            "height" if g.split else "uniform",
            g.n,
            "N",
            g.N,
            "C²",
            g.q,
            float(g.q),
            "selected" if g == best else "",
        )
        if args.all or g == best:
            cut = None
            if args.certify and not args.full_ldl and g.split and g.N > 3:
                from common_eigen import brackets, certify_grid, mean_barrier
                from shared import Family

                fam = Family(g)
                try:
                    cut = mean_barrier(fam)
                    print("common cut", float(cut.theta), "inertia", cut.count)
                except ArithmeticError as exc:
                    print("using full LDL:", exc)
            for kind, K, M, v, f in variants(g):
                emit(args.out, g, xy, kind, f)
                print("  ", kind, "flips", sum(f), "approx", v)
                if args.certify:
                    if cut is not None:
                        try:
                            # Reconstruct from the mask, to bind this certificate to this family.
                            k0, m0 = fam.exact(f)
                            if k0 != {a: 2 * w for a, w in K.items()} or m0 != {
                                a: 2 * w for a, w in M.items()
                            }:
                                raise ValueError("assembly mismatch")
                            pairs = certify_grid(g, k0, m0, fam.unit, cut, proposed=brackets(v))
                            for j, (l, h) in enumerate(pairs, 1):
                                certified.append(
                                    dict(
                                        mesh=kind,
                                        N=g.N,
                                        j=j,
                                        disc_L=str(l),
                                        disc_U=str(h),
                                        method="joint",
                                        shift=str(cut.shift),
                                        theta=str(cut.theta),
                                        count=cut.count,
                                        cont_L=str(l / (1 + g.q * l)),
                                        cont_U=str(h),
                                    )
                                )
                            continue
                        except ArithmeticError as exc:
                            print("using full LDL:", exc)
                    for j in range(1, 4):
                        l, h, L, U, il, iu, bits = g.bound(K, M, v[j - 1], j)
                        certified.append(
                            dict(
                                mesh=kind,
                                N=g.N,
                                j=j,
                                disc_L=str(l),
                                disc_U=str(h),
                                neg_L=il,
                                neg_U=iu,
                                bits=bits,
                                cont_L=str(L),
                                cont_U=str(U),
                            )
                        )
    if args.certify:
        result = []
        for j in range(1, 4):
            sel = [r for r in certified if r["j"] == j]
            L = max(Q(r["cont_L"]) for r in sel)
            U = min(Q(r["cont_U"]) for r in sel)
            if L > U:
                raise ArithmeticError("inconsistent enclosures")
            result.append(dict(j=j, L=str(L), U=str(U), width=str(U - L)))
            print("level", j, "~", float(L), float(U), "exact endpoints in intervals.json")
        with (args.out / "intervals.json").open("x") as fp:
            json.dump(dict(intersection=result, records=certified), fp, indent=2)


if __name__ == "__main__":
    main()
