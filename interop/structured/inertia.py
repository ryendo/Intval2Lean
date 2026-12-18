# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""All-node inertia by interval LDL with midpoint-free pivot sign decisions."""

from functools import lru_cache

from flint import arb, ctx
from p1 import DIRS, nodes


def nested(points, leaf=10):
    if len(points) <= leaf:
        return sorted(points)

    # A separator orthogonal to any of the three index axes separates graph neighbors.
    def key(p, k):
        return p[k] if k != 2 else p[0] + p[1]

    axis = max(
        range(3), key=lambda k: max(key(z, k) for z in points) - min(key(z, k) for z in points)
    )
    values = sorted(key(p, axis) for p in points)
    mid = values[len(values) // 2]
    l, m, r = [], [], []
    for p in points:
        t = key(p, axis)
        (l if t < mid else m if t == mid else r).append(p)
    if not l or not r:
        return sorted(points)
    return nested(l, leaf) + nested(r, leaf) + sorted(m)


@lru_cache(12)
def pattern(n, nd):
    pts = nodes(n)
    if nd:
        pts = nested(pts)
    perm = {p: i for i, p in enumerate(pts)}
    edges = [[] for _ in pts]
    for k, (i, j) in enumerate(pts):
        for t, (u, v) in enumerate(DIRS):
            dest = perm.get((i + u, j + v))
            if dest is not None:
                edges[min(k, dest)].append((max(k, dest), t))
    return edges


def counts(n, T, h, S, nd=True, prec=192, symbolic=False):
    """K - (h/S) M times a positive scalar. n, h, S are integers."""
    if n < 3 or S <= 0 or T.scale <= 0:
        raise ValueError("invalid data")
    w = T.weights()
    A, B, D = T.ints()
    # T.scale rescales only the physical mass.
    fac = 12 * n * n * S * T.scale.denominator
    mass = h * B * B * T.scale.numerator
    diagonal = 2 * fac * sum(w) - 6 * mass
    off = [-fac * k - mass for k in w]
    edges = pattern(n, nd)
    neg = fill = updates = front = 0
    with ctx.workprec(prec):
        diag = arb(diagonal)
        vals = [arb(t) for t in off]
        G = [{i: diag, **{j: vals[t] for j, t in e}} for i, e in enumerate(edges)]
        zero = arb(0)
        for i in range(len(G)):
            row = G[i]
            G[i] = None
            p = row.pop(i)
            js = sorted(row)
            d = len(js)
            fill += 1 + d
            front = max(front, d)
            updates += d * (d + 1) // 2
            if not symbolic:
                if p < 0:
                    neg += 1
                elif not p > 0:
                    raise ArithmeticError(f"undecided pivot {i} at {prec} bits")
            for l, j in enumerate(js):
                tgt = G[j]
                if symbolic:
                    for k in js[l:]:
                        tgt[k] = zero
                else:
                    f = row[j] / p
                    for k in js[l:]:
                        tgt[k] = tgt.get(k, zero) - f * row[k]
    return neg, fill, updates, front


def certify(T, n, vals, digits=9, nd=True):
    scale = 10**digits
    result = []
    for j, v in enumerate(vals, 1):
        mid = round(v * scale)
        for w in [2, 8, 32, 128, 512]:
            lo, hi = mid - w, mid + w
            for bits in [128, 256, 512, 1024]:
                try:
                    low = counts(n, T, lo, scale, nd, bits)
                    high = counts(n, T, hi, scale, nd, bits)
                    break
                except ArithmeticError:
                    if bits == 1024:
                        raise
            if low[0] < j <= high[0]:
                result.append((j, lo, hi, scale, low[0], high[0], bits, *high[1:]))
                break
        else:
            raise ValueError("could not bracket eigenvalue")
    return result
