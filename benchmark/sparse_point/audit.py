"""Audit the actual Lean declarations against the West Matrix Market data.

Run Readback.lean on Case.olean first. This is an external data audit, separate
from the Lean proof. It compares sparse maps, including all implicit zeros.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
import json
import math
from pathlib import Path
import re
import struct
import tomllib


def require(test, why):
    if not test:
        raise ValueError(why)


def read_mm(path):
    lines = path.read_text().splitlines()
    require(lines[0] == "%%MatrixMarket matrix coordinate real general", "format")
    rows = iter(s for s in lines[1:] if s.strip() and not s.startswith("%"))
    m, n, count = map(int, next(rows).split())
    require(m == n, "not square")
    a = {}
    for line in rows:
        i, j, token = line.split()
        ij = int(i) - 1, int(j) - 1
        require(0 <= ij[0] < m and 0 <= ij[1] < n and ij not in a, "bad coordinate")
        a[ij] = F(float(token))  # exact value of the parsed binary64 number
    require(len(a) == count, "entry count")
    return n, {k: v for k, v in a.items() if v}


def outward(x):
    z = float(x)
    l = math.nextafter(z, -math.inf) if F(z) > x else z
    h = math.nextafter(z, math.inf) if F(z) < x else z
    return F(l), F(h)


def reference(a):
    rows = defaultdict(list)
    for (i, j), v in a.items():
        rows[i].append((j, v))
    product = defaultdict(F)
    for (i, k), v in a.items():
        for j, w in rows[k]:
            product[i, j] += v * w
    ab = {ij: outward(x) for ij, x in product.items() if x}
    points = {k: (v, v) for k, v in a.items()}
    return dict(A=points, B=points, C=ab)


def read_numbers(path, n):
    d = {k: {} for k in "ABLU"}
    with path.open() as f:
        prefix, *grid = next(f).split()
        m, inner, p, da, db, r, t = map(int, grid)
        require(prefix == "grid" and m == inner == p == n, "dimensions")
        require(da > 0 and db > 0 and 0 <= r <= t, "invalid grid")
        scales = dict(A=da, B=db, L=da * db, U=da * db)
        for line in f:
            key, *record = line.split()
            i, j, x = map(int, record)
            require(0 <= i < n and 0 <= j < n and x != 0, "invalid entry")
            require((i, j) not in d[key], "duplicate entry")
            d[key][i, j] = F(x, scales[key])
    boxes = {k: {ij: (x, x) for ij, x in d[k].items()} for k in "AB"}
    boxes["C"] = {ij: (d["L"].get(ij, 0), d["U"].get(ij, 0))
                  for ij in d["L"].keys() | d["U"].keys()}
    return boxes, t + 2


def old_structural(path, n):
    """Independent decoder for the original expanded west0067 certificate."""
    require(sha256(path.read_bytes()).hexdigest() ==
            "0446b26beae253191f57e7a8bd1de018224724707d984defde7bcd3b6bee5550",
            "unknown original certificate")
    s = path.read_text()
    stride = 1 + int(re.search(r"def cfg : Config \d+ \d+ := ⟨(\d+)", s)[1])
    a, b = map(int, re.search(r"def output := outputBoxes rows (\d+) (\d+)", s).groups())
    ret = {}
    for key, prefix, scale in [("A", "a", a), ("B", "r", b), ("C", "c", a*b)]:
        boxes = {}
        rows = re.findall(r"^private def " + prefix + r"(\d+) : (.+)$", s, re.M)
        require(len(rows) == n, "row count")
        for i, (idx, row) in enumerate(rows):
            require(int(idx) == i+1, "old row order")
            words = [int(x, 16) for x in re.findall(r"0x[\da-fA-F]+", row)]
            if key == "A":
                bits = int(re.search(r"Kernel\.input \d+ (\d+)", row)[1])
                offset = words.pop(0)
            else:
                layout = "d" if key == "B" else "c"
                offset = int(re.search(layout + r"Layout : Bulk.Layout .*? := ⟨\d+,(0x\w+),", s)[1], 16)
                bits = stride
            x, y = words[:2]
            for j in range(n):
                l = F((x % (1 << bits)) - offset, scale)
                h = l + F(y % (1 << bits), scale)
                if l or h:
                    boxes[i, j] = l, h
                x >>= bits
                y >>= bits
            require(x == y == 0, "excess bits")
        ret[key] = boxes
    return ret


def digest(n, boxes):
    """Reproduce the original CSC digest on little-endian, 64-bit Julia."""
    h = sha256(str((n, n)).encode("ascii"))
    indices = sorted(boxes, key=lambda ij: ij[::-1])
    for k in (0, 1):
        for ij in indices:
            h.update(struct.pack("<q", ij[k]+1))
    for ij in indices:
        l, u = boxes[ij]
        require(F(float(l)) == l and F(float(u)) == u and l <= u, "invalid binary64 bounds")
        h.update(struct.pack("<dd", float(l), float(u)))
    return h.hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("matrix", type=Path)
    ap.add_argument("case", type=Path)
    ap.add_argument("--legacy", type=Path, help="the expanded west0067 Case.lean")
    args = ap.parse_args()
    n, a = read_mm(args.matrix)
    ref = reference(a)
    actual, stride = read_numbers(args.case / "numbers.txt", n)
    require(actual == ref, "stored Lean data disagree with the independent exact product")
    if args.legacy:
        require(old_structural(args.legacy, n) == actual, "original and new endpoints differ")
    gen = tomllib.loads((args.case / "generation.toml").read_text())
    hashes = {key: digest(n, boxes) for key, boxes in actual.items()}
    require(all(gen[k] == v for k, v in hashes.items()), "Julia digest mismatch")
    print(json.dumps({
        "status": "ok", "n": n, "boxes_checked": 3*n*n, "nnz_A": len(a),
        "support_C": len(ref["C"]), "nonpoint_C": sum(l < u for l, u in ref["C"].values()),
        "stride": stride, "legacy_matched": bool(args.legacy), "digests": hashes,
        "mtx_sha256": sha256(args.matrix.read_bytes()).hexdigest(),
        "source_sha256": sha256((args.case / "Case.lean").read_bytes()).hexdigest(),
        "numbers_sha256": sha256((args.case / "numbers.txt").read_bytes()).hexdigest()
    }, indent=2))


if __name__ == "__main__":
    main()
