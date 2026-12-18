# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
if not __debug__:
    raise RuntimeError("assertions must be enabled")

import csv
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal, localcontext
from fractions import Fraction as Q


def fmt(x, direction):
    with localcontext() as c:
        c.prec = 32
        return (Decimal(x.numerator) / x.denominator).quantize(
            Decimal("0.000000001"), rounding=direction
        )


def rows(file):
    with open("data/" + file + ".csv") as f:
        return list(csv.DictReader(f))


with open("data/comparison.csv", "w") as f:
    w = csv.writer(f)
    w.writerow(
        [
            "shape",
            "a",
            "b",
            "free_nodes",
            "j",
            "uniform_L",
            "uniform_U",
            "height_L",
            "height_U",
            "uniform_width_over_height_width",
            "height_L_mesh",
            "height_U_mesh",
            "extra_nodes",
            "corrected_U",
            "all_bubbles",
            "all_corrected_U",
        ]
    )
    for tag, a, b in [("acute", 0.35, 0.86), ("obtuse", 0.3, 0.26), ("thin", 0.35, 0.10)]:
        t = rows("mesh_" + tag)
        for n in (36, 1225):
            for j in range(1, 4):
                z = [r for r in t if int(r["N"]) == n and int(r["j"]) == j]
                p, q = Q(z[0]["cont_lo"]), Q(z[0]["cont_hi"])
                low = max(z[1:], key=lambda r: Q(r["cont_lo"]))
                high = min(z[1:], key=lambda r: Q(r["cont_hi"]))
                l, u = Q(low["cont_lo"]), Q(high["cont_hi"])
                assert l < u and max(l, p) < min(u, q)
                flds = [
                    tag,
                    a,
                    b,
                    n,
                    j,
                    fmt(p, ROUND_FLOOR),
                    fmt(q, ROUND_CEILING),
                    fmt(l, ROUND_FLOOR),
                    fmt(u, ROUND_CEILING),
                    round(float((q - p) / (u - l)), 8),
                    low["grid"],
                    high["grid"],
                ]
                if n == 1225:
                    for k in (126, 1260):
                        V = min(
                            Q(r["upper"])
                            for r in rows("bubble_" + tag)
                            if int(r["extra"]) == k and int(r["j"]) == j
                        )
                        assert l < V
                        flds.extend([k, fmt(V, ROUND_CEILING)])
                else:
                    flds.extend([""] * 4)
                w.writerow(flds)
