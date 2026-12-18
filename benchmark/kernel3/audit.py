"""Independent readback of the numerical endpoint data, outside the proof.
Each comparison uses exact integer cross products against binary64 rationals.
"""

import hashlib
import re
import struct
import sys
import tomllib
from pathlib import Path

sys.path.insert(1, str(Path(__file__).resolve().parents[1] / "kernel2"))
from readback import audit as original


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def inputs(root, n, key):
    d = root / "data" / str(n)
    return d if key == "ia" else d / key


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def row_digits(x, bits, count):
    require(bits % 4 == 0, "expected nibble stride")
    step = bits // 4
    word = x[2:].zfill(step * count)
    require(len(word) == step * count, "oversized field")
    return (int(word[j - step : j], 16) for j in range(len(word), 0, -step))


def compare(data, n, i, j, l, h, den):
    x, y = struct.unpack_from("<dd", data, 16 * (i + n * j))
    for actual, expected in ((l, x), (h, y)):
        p, q = expected.as_integer_ratio()
        require(actual * q == den * p, (i, j, expected))
    require(l <= h, "reversed interval")


def fused(src, d, n, key):
    groups, k, p, w = map(
        int, re.search(r"Constants (\d+) (\d+) (\d+) (\d+) cfg.a", src).groups()
    )
    require(groups * k == n == p, "shape")
    scales = list(
        map(
            int,
            re.findall(
                r"def input[AB] := SeparableProduct.scaledBoxes .* (\d+)\n", src
            ),
        )
    )
    require(len(scales) == 2 and min(scales) > 0, "input scales")
    require(f"rows) ({scales[0]}*{scales[1]})" in src, "output scale")
    scales.append(scales[0] * scales[1])
    compact = re.search(r"compactWidth : ℕ := (\d+)", src)
    # Replay the submitted shift/mask sequence, rather than assuming it spreads
    # the output words correctly.
    steps = []
    if compact:
        masks = re.search(r"def spreadSteps .*? := \[([^\]]*)\]", src)[1]
        steps = [
            (int(a), int(b, 16))
            for a, b in re.findall(r"\((\d+), (?:\(packed_nat% )?(0x[0-9a-f]+)", masks)
        ]
        require(steps, "missing masks")

    def spread(x):
        v = int(x, 16)
        for shift, mask in steps:
            v = (v | (v << shift)) & mask
        return hex(v)

    def fields(s):
        return re.findall(r"0x[0-9a-f]+", s)

    right = re.search(r"private def rightWords .*? := \[\n([^\]]*)\]", src)[
        1
    ].splitlines()
    blocks = re.findall(r"private def entries(\d+) .*? := \[\n([^\]]*)\]", src)
    require(len(right) == groups and blocks, "input rows")
    rows = []
    for index, (num, words) in enumerate(blocks, 1):
        require(
            int(num) == index and f"Fused.collect testRow makeRow entries{num} " in src,
            "row order",
        )
        rows.extend(words.splitlines())
    ids = re.search(r"private def rows : .*? := (.*)", src)[1]
    require(
        len(rows) == n
        and list(map(int, re.findall(r"rows(\d+)", ids)))
        == list(range(1, len(blocks) + 1)),
        "row assembly",
    )
    for letter, file, scale in zip("ABC", ("A", "B", key), scales):
        data = (d / file).read_bytes()
        require(len(data) == 16 * n * n, "fixture length")
        width, offset = map(
            int,
            re.search(
                letter.lower() + r"Layout : Bulk.Layout .*? := ⟨(\d+),(\d+),", src
            ).groups(),
        )
        gap = re.search(
            r"def gaps"
            + letter
            + r" .*?hex_payload% (\d+) \"([0-9a-f]*)\", (\d+), (\d+), CenterRadius.word",
            src,
        )
        raw = gap[2]
        digits, den = int(gap[3]), int(gap[4])
        require(
            den > 0 and int(gap[1]) == len(raw) == 2 * n * n * digits,
            "gap length or denominator",
        )
        factor = -scale if letter == "C" else scale
        bs = k if letter == "B" else 1
        stride = w * k if letter == "C" else w
        for i, line in enumerate(right if letter == "B" else rows):
            words = fields(line)
            require(len(words) == (2 if letter == "B" else 4), "words")
            left, span = words[-2:] if letter == "C" else words[:2]
            if letter == "C" and compact:
                require(line.count("spreadOutput ") == 2, "spread")
                left, span = spread(left), spread(span)
            for j, (x, y) in enumerate(
                zip(row_digits(left, stride, n * bs), row_digits(span, stride, n * bs))
            ):
                r, s = (i * k + k - 1 - j % k, j // k) if letter == "B" else (i, j)
                require(max(x, y) < 1 << width, "unused high bits")
                l, h = (x - offset) * den, (x - offset + y) * den
                if digits:
                    pos = 2 * (n * r + s) * digits
                    l += factor * int(raw[pos : pos + digits], 16)
                    h -= factor * int(raw[pos + digits : pos + 2 * digits], 16)
                compare(data, n, r, s, l, h, den * scale)
    return {
        "stride": w,
        "block": k,
        "rhs_bits": n * k * w,
        "grid_bits": scales[0].bit_length() - 1,
        "long_bits": w * (k + n * k - 1),
        "block_products_upper": 4 * n * groups,
        "checks": len(blocks),
    }


def packed(path, d, n, key):
    # The prior auto backend at large orders writes very long profile lines.
    # Process these sequentially instead of caching millions of Fractions.
    with path.open() as f:
        scales = next(
            re.search(r"outputBoxes rows (\d+) (\d+)", line)
            for line in f
            if "outputBoxes rows" in line
        )
    a, b = map(int, scales.groups())
    rows = {"a": 0, "r": 0, "c": 0}
    data = {tag: (d / file).read_bytes() for tag, file in zip("arc", ("A", "B", key))}
    with path.open() as f:
        for line in f:
            match = re.match(r"private def ([arc])(\d+) : ", line)
            if not match:
                continue
            tag = match[1]
            i = rows[tag]
            require(int(match[2]) == i + 1, "packed row order")
            rows[tag] += 1
            bits, offset, l, h = re.search(
                r"unpack \d+ (\d+) (0x\w+) (0x\w+) (0x\w+),", line
            ).groups()
            bits, offset = int(bits), int(offset, 16)
            scale = {"a": a, "r": b, "c": a * b}[tag]
            for j, (x, y) in enumerate(
                zip(row_digits(l, bits, n), row_digits(h, bits, n))
            ):
                compare(data[tag], n, i, j, x - offset, y - offset, scale)
    require(set(rows.values()) == {n}, "missing row")


def points(src, d, n, key):
    scales = list(
        map(int, re.findall(r"def (?:input[AB]|output) := model \w+ (\d+)", src))
    )
    require(len(scales) == 3, "point scales")
    right = dict(re.findall(r"private def (bRow\d+) : Packed .*?\[([^\]]*)\]", src))
    pairs = {
        name: (a, c)
        for name, a, c in re.findall(
            r"private def (pair\d+) : ProductRow .*?\n  .*?\[([^\]]*)\].*?\n  .*?\[([^\]]*)\]",
            src,
        )
    }
    rr, pp = (
        re.search("private def " + name + r" : Rows .*?\[([^\]]*)\]", src)[1].split(",")
        for name in ("right", "pairs")
    )
    require(len(rr) == len(pp) == n, "point row count")
    for file, scale, rows in zip(
        ("A", "B", key),
        scales,
        ([pairs[x][0] for x in pp], [right[x] for x in rr], [pairs[x][1] for x in pp]),
    ):
        data = (d / file).read_bytes()
        for i, row in enumerate(rows):
            values = list(map(int, row.split(",")))
            require(len(values) == n, "point column count")
            for j, z in enumerate(values):
                compare(data, n, i, j, z, z, scale)


def audit(case, root):
    _method, size, key = case.name.split("-")
    n = int(size)
    d = inputs(root, n, key)
    path = case / "Case.lean"
    rec = {"inputs": {f: digest(d / f) for f in ("A", "B", key)}}
    if not path.is_file():
        require(
            tomllib.loads((case / "generation.toml").read_text())["status"]
            == "ineligible",
            case,
        )
        return rec
    rec["source"] = digest(path)
    with path.open() as f:
        first = f.readline()
    if "PackedInterval" in first:
        packed(path, d, n, key)
    elif "RadixRows" in first:
        points(path.read_text(), d, n, key)
    elif "Fused" in first or "ZeroChannel" in first:
        rec.update(fused(path.read_text(), d, n, key))
    else:
        require(original(case, root / "data", directory=d) == 6 * n * n, case)
    rec["endpoints"] = 6 * n * n
    return rec


if __name__ == "__main__":
    import json

    root = Path(sys.argv[1])
    read = {}
    for case in sorted((root / "study").iterdir()):
        if not (case / "generation.toml").is_file():
            continue
        print(case.name, flush=True)
        rec = audit(case, root)
        read[case.name] = rec
        (case / "read.json").write_text(json.dumps(rec, indent=2) + "\n")
