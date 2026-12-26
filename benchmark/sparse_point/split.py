"""Count supported scalar products and test a rigorous symmetric tail bound."""
import argparse
from collections import defaultdict
import json
from pathlib import Path

from audit import read_mm, reference, require


def study(path, narrow=True):
    n, a = read_mm(path)
    d = max(x.denominator for x in a.values())
    c = reference(a)["C"]
    rows = [[] for _ in range(n)]
    cols = [[] for _ in range(n)]
    for (i, j), x in a.items():
        rows[i].append((j, int(x*d)))
        cols[j].append(i)
    k = min(max(map(len, rows)), max(map(len, cols)))
    w = (53-(k-1).bit_length())//2
    limit = w
    bits = max(abs(int(x*d)).bit_length() for x in a.values())
    slices = (bits+w-1)//w
    if narrow:
        w = (bits+slices-1)//slices
    base = 1 << w
    pair_count = scalar_groups = slice_pairs = exact_cells = 0
    low_pairs = low_cells = saved_pairs = saved_cells = 0
    fallback = []
    packed_fallback = []
    packed_pairs = 0
    packed_groups = 0

    def parts(x):
        return sum(((abs(x) >> s) % base) != 0 for s in range(0, x.bit_length(), w))

    def low(x):
        return (1 if x >= 0 else -1) * (abs(x) % base)

    for i, row in enumerate(rows):
        approx = defaultdict(int)
        terms = defaultdict(int)
        packed_head = defaultdict(int)
        packed_error = defaultdict(int)
        for t, u in row:
            scalar_groups += len({v for j, v in rows[t]})
            for j, v in rows[t]:
                pair_count += 1
                slice_pairs += parts(u)*parts(v)
                r, s = u % base, v % base
                packed_head[j] += u*(v-s) + (u-r)*s
                if r and s:
                    packed_pairs += 1
                    packed_error[j] += (base-1)*s
                b, f = low(u), low(v)
                approx[j] += (u-b)*v + b*(v-f)
                if b and f:
                    low_pairs += 1
                    terms[j] += 1
        for j, z in approx.items():
            lo, hi = (x*d*d for x in c.get((i, j), (0, 0)))
            if packed_error[j]:
                packed_groups += 1
            if not (lo <= packed_head[j] and packed_head[j]+packed_error[j] <= hi):
                packed_fallback.append([i+1,j+1])
            gap = terms[j]*(base-1)**2
            if not gap:
                require(lo <= z <= hi, "wrong exact product")
                exact_cells += 1
                continue
            low_cells += 1
            if lo < z-gap and z+gap < hi:
                saved_cells += 1
                saved_pairs += terms[j]
            else:
                fallback.append([i+1,j+1])
    return dict(n=n, dense=n**3, nonzero_pairs=pair_count, scalar_groups=scalar_groups,
                packed_groups=sum(len({a for k, a in row}) for row in rows),
                terms_per_dot_bound=k, fp64_slice_bits=w, maximum_width=limit,
                slices=slices, scaled_bits=bits, nonzero_slice_pairs=slice_pairs,
                exact_cells_without_low_pairs=exact_cells, low_pairs=low_pairs, low_cells=low_cells,
                saved_pairs=saved_pairs, saved_cells=saved_cells, fallback_cells=low_cells-saved_cells,
                fallback_indices=fallback, packed_low_pairs=packed_pairs,
                packed_low_cells=packed_groups, packed_fallback=packed_fallback)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("matrix", type=Path)
    path = ap.parse_args().matrix
    print(json.dumps({"balanced": study(path), "maximum_width": study(path, False)}, indent=2))
