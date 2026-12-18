"""Independent readback of every submitted integer endpoint in this study."""

import hashlib
import re
import struct
import sys
from pathlib import Path

sys.path.insert(1, str(Path(__file__).resolve().parents[1] / "kernel3"))
from audit import digest, require, row_digits


def words(line):
    return re.findall(r"0x[0-9a-f]+", line)


def unpack(src, i):
    steps = re.findall(r"def spreadSteps .*? := \[([^\]]*)\]", src)
    masks = [
        (int(a), int(b, 16))
        for a, b in re.findall(r"\((\d+), (?:\(packed_nat% )?(0x[0-9a-f]+)", steps[i])
    ]
    require(masks, "missing decoder")

    def spread(x):
        v = int(x, 16)
        for shift, mask in masks:
            v = (v | (v << shift)) & mask
        return hex(v)

    return spread


def offsets(src, letter, n):
    line = re.search("private def offsets" + letter + " .*", src)[0]
    pairs = re.search(r'ColumnCover.pairs \(ascii_payload% (\d+) "([a-p]+)"\) 1$', line)
    if pairs:
        data = pairs[2].encode()
        require(len(data) == int(pairs[1]) == n * n, "pair length")
        return lambda k: divmod(data[k] - 97, 4)
    raw = re.search(
        r'hex_payload% (\d+) "([a-f0-9]+)", (\d+), 1, CenterRadius.word⟩$', line
    )
    data, d = raw[2], int(raw[3])
    require(len(data) == int(raw[1]) == 2 * d * n * n, "offset length")
    return lambda k: (
        int(data[2 * d * k : 2 * d * k + d], 16),
        int(data[2 * d * k + d : 2 * d * k + 2 * d], 16),
    )


def decode(case, data):
    n = int(case.name.split("-")[1])
    src = (case / "Case.lean").read_text()
    g, k, p, w = map(
        int, re.search(r"Constants (\d+) (\d+) (\d+) (\d+) cfg.a", src).groups()
    )
    thin = "ColumnCover.enclosed" in src
    require(g * k == n and p == (1 if thin else n), "shape")
    require(
        len(
            re.findall(
                r'def gaps[ABC] : DirectedGrid.Gaps .*hex_payload% 0 "", 0, 1,', src
            )
        )
        == 3,
        "grid",
    )
    require(
        re.findall(r"def input[AB] := SeparableProduct.scaledBoxes .* (\d+)\n", src)
        == ["1", "1"]
        and "rows) (1*1)" in src,
        "non-integral",
    )
    right = re.search(r"private def rightWords .*? := \[\n([^\]]*)\]", src)[
        1
    ].splitlines()
    rows = []
    groups = re.findall(
        r"private def entries(\d+) : List Fused.Raw := (.*?)\[\n([^\]]*)\]", src
    )
    compressed = "row_words%" in src
    for num, (idx, prefix, block) in enumerate(groups, 1):
        require(
            int(idx) == num and f"Fused.collect testRow makeRow entries{num} " in src,
            "group",
        )
        expected = "row_words% InputFields.spreadOutput " + (
            "(fun x => x) " if thin else "spreadOutput "
        )
        require(prefix == (expected if compressed else ""), "row decoder")
        rows.extend(block.splitlines())
    assembly = re.search("private def rows : .*? := (.*)", src)[1]
    require(
        list(map(int, re.findall(r"rows(\d+)", assembly)))
        == list(range(1, len(groups) + 1)),
        "order",
    )
    require(len(right) == g and len(rows) == n, "row count")
    if thin:
        weights = re.search(
            r"ColumnCover.cyclic (\d+) 1 \(by decide \+kernel\) #\[([^\]]+)\]", src
        )
        scales = [int(v) + 1 for v in weights[2].split(",")]
        require(len(scales) == int(weights[1]) == n and min(scales) > 0, "scales")
    for label in "ABC":
        entry = struct.Struct("<dd")
        buf = (data / label).read_bytes()
        require(len(buf) == entry.size * n * n, "bytes")
        width, off = map(
            int,
            re.search(
                label.lower() + r"Layout : Bulk.Layout .*? := ⟨(\d+),(\d+),", src
            ).groups(),
        )
        stride = w * k if label == "C" else w
        bs = k if label == "B" else 1
        length = bs * (n if label == "A" else p)
        avoid = 1 << width
        spread = None
        if compressed and label == "A":
            spread = unpack(src, -1)
        if label == "C" and not thin:
            spread = unpack(src, 0)
        if thin and label != "A":
            delta = offsets(src, label, n)
        count = 0
        for i, line in enumerate(right if label == "B" else rows):
            fields = words(line)
            require(len(fields) == (2 if label == "B" else 4), "field count")
            if label == "C" and not thin and not compressed:
                require(line.count("spreadOutput ") == 2, "wrong spread")
            l, v = fields[-2:] if label == "C" else fields[:2]
            if spread:
                l, v = spread(l), spread(v)
            for j, (x, y) in enumerate(
                zip(row_digits(l, stride, length), row_digits(v, stride, length))
            ):
                require(max(x, y) < avoid, "high field")
                t, u = (i * k + k - 1 - j % k, j // k) if label == "B" else (i, j)
                lo, hi = x - off, x - off + y
                if thin and label != "A":
                    for col, s in enumerate(scales):
                        a, b = delta(t * n + col)
                        if label == "B":
                            z = min(hi * s, lo * s + a)
                            pair = z, max(z, hi * s - b)
                        else:
                            pair = lo * s - a, hi * s + b
                        if pair != entry.unpack_from(buf, 16 * (t + n * col)):
                            raise ValueError((label, t, col))
                        count += 1
                else:
                    if (lo, hi) != entry.unpack_from(buf, 16 * (t + n * u)):
                        raise ValueError((label, t, u))
                    count += 1
        require(count == n * n, "missing entries")
    return {
        "endpoints": 6 * n * n,
        "stride": w,
        "block": k,
        "inner_blocks": g,
        "prototypes": p,
        "rhs_bits": w * k * p,
        "long_bits": w * (k + k * p - 1),
        "block_products": 4 * n * g,
        "inputs": {x: digest(data / x) for x in "ABC"},
        "source": hashlib.sha256(src.encode()).hexdigest(),
    }


if __name__ == "__main__":
    import json

    for name in sys.argv[1:]:
        d = Path(name)
        out = d / "decode.json"
        if not out.exists():
            info = decode(d, d.parents[1] / "data" / d.name.split("-")[1])
            out.write_text(json.dumps(info, indent=2) + "\n")
            print(d.name, info["endpoints"], flush=True)
