"""Independent endpoint checks for the square benchmark cases (not part of the Lean proof)."""

import re
import struct
from fractions import Fraction
from functools import lru_cache


@lru_cache(None)
def boxes(path, n):
    raw = path.read_bytes()
    if len(raw) != 16 * n * n:
        raise ValueError(path)
    return [(Fraction(x), Fraction(y)) for x, y in struct.iter_unpack("<dd", raw)]


def audit(case, data, *, directory=None):
    method, size, key = case.name.split("-")
    directory = directory or data / size
    n = int(size)
    src = (case / "Case.lean").read_text()
    if method in {"norm", "dense", "literal", "direct"} and "ConvolutionEnclosure.enclosed" not in src:
        # The generic and tactic baselines emit literal rationals in row order.
        for name, file in (("inputA", "A"), ("inputB", "B"), ("output", key)):
            matrix = re.search(
                rf"^def {name} : Boxes {n} {n} :=\n  (.*)$", src, re.MULTILINE
            )[1]
            values = re.findall(r"⟨([^,]+), ([^⟩]+)⟩", matrix)
            actual = [Fraction(v.strip("()").replace(" ", "")) for pair in values for v in pair]
            frozen = boxes(directory / file, n)
            if actual != [v for i in range(n) for pair in frozen[i::n] for v in pair]:
                raise ValueError((case, file))
        return 6 * n * n
    conv = "ConvolutionEnclosure.enclosed" in src
    if conv:
        groups, k, p, stride = map(
            int, re.search(r"Constants (\d+) (\d+) (\d+) (\d+) cfg.a", src).groups()
        )
        compact = int(re.search(r"compactWidth : ℕ := (\d+)", src)[1])
        if groups * k != n or p != n:
            raise ValueError("shape")
        scales = list(
            map(
                int,
                re.findall(
                    r"def input[AB] := SeparableProduct.scaledBoxes .* (\d+)\n", src
                ),
            )
        )
    else:
        stride = 1 + int(re.search(r"def cfg : Config \d+ \d+ := ⟨(\d+)", src)[1])
        scales = list(
            map(
                int,
                re.search(
                    r"def output := outputBoxes rows (\d+) (\d+)\n", src
                ).groups(),
            )
        )
    a, b = scales
    for letter, prefix, file, scale in (
        ("A", "a", "A", a),
        ("B", "r", "B", b),
        ("C", "c", key, a * b),
    ):
        expected = boxes(directory / file, n)
        if conv:
            offset = int(
                re.search(
                    letter.lower() + r"Layout : Bulk.Layout .*? := ⟨\d+,(\d+),", src
                )[1]
            )
            if "DirectedGrid.grouped" in src:
                digits, den = map(
                    int,
                    re.search(
                        letter + r"Gaps1,(\d+),(\d+),CenterRadius.word7", src
                    ).groups(),
                )
                raw = (case / (letter + "Gaps1.a7")).read_bytes()
                if any(v > 127 for v in raw):
                    raise ValueError("non-ASCII gap")

                def gap(i, raw=raw, digits=digits, den=den):
                    x = 0
                    for v in raw[i * digits : (i + 1) * digits]:
                        x = 128 * x + v
                    return Fraction(x, den)
            else:
                raw, digits, den = re.search(
                    "def gaps"
                    + letter
                    + r' .*?hex_payload% \d+ "([0-9a-f]+)", (\d+), (\d+),',
                    src,
                ).groups()
                digits, den = int(digits), int(den)

                def gap(i, raw=raw, digits=digits, den=den):
                    return Fraction(int(raw[i * digits : (i + 1) * digits], 16), den)

            if len(raw) != 2 * n * n * digits:
                raise ValueError("truncated gap stream")
        lines = re.findall(rf"^private def {prefix}(\d+) : (.*)$", src, re.MULTILINE)
        if len(lines) != (groups if conv and letter == "B" else n):
            raise ValueError("row count")
        for i, (idx, line) in enumerate(lines):
            if int(idx) != i + 1:
                raise ValueError("row order")
            width = "unpack" not in line
            if not width:
                bits, off, l, h = re.search(
                    r"unpack \d+ (\d+) (0x\w+) (0x\w+) (0x\w+),", line
                ).groups()
                bits, offset = int(bits), int(off, 16)
                words = [int(x, 16) for x in (l, h)]
            elif "Kernel.input" in line:
                bits, off, l, h = re.search(
                    r"Kernel.input \d+ (\d+) (0x\w+) cfg.a (0x\w+) (0x\w+) ", line
                ).groups()
                bits, offset = int(bits), int(off, 16)
                words = [int(x, 16) for x in (l, h)]
            else:
                if not conv:
                    layout = "d" if letter == "B" else "c"
                    offset = int(
                        re.search(
                            layout + r"Layout : Bulk.Layout .*? := ⟨\d+,(0x\w+),", src
                        )[1],
                        16,
                    )
                bits = compact if conv and letter == "C" else stride
                words = []
                for token, f, at, length in re.findall(
                    r'(0x[0-9a-f]+)|word_at% "([^"]+)" (\d+) (\d+)', line
                )[:2]:
                    if token:
                        words.append(int(token, 16))
                    else:
                        with (case / f).open("rb") as stream:
                            stream.seek(int(at))
                            block = stream.read(int(length))
                        if len(block) != int(length):
                            raise ValueError("truncated binary literal")
                        words.append(int.from_bytes(block, "big"))
            blockrow = conv and letter == "B"
            count = n * k if blockrow else n
            if len(words) != 2 or max(words).bit_length() > count * bits:
                raise ValueError("field count")
            for j in range(count):
                r, s = (i * k + k - 1 - j % k, j // k) if blockrow else (i, j)
                x, y = [(w >> (bits * j)) % (1 << bits) for w in words]
                lo = Fraction(x - offset, scale)
                hi = lo + Fraction(y, scale) if width else Fraction(y - offset, scale)
                if conv:
                    sign = -1 if letter == "C" else 1
                    pos = 2 * (n * r + s)
                    lo += sign * gap(pos)
                    hi -= sign * gap(pos + 1)
                if (lo, hi) != expected[r + n * s]:
                    raise ValueError((case, letter, r, s))
    return 6 * n * n
