"""Compare a generated convolution certificate's exact data with the original binary64 files.

For a square benchmark: python benchmark/audit_convolution.py BUNDLE INPUTS --shape N N N
For a panel of that benchmark also supply its one-based --row-start and --column-start.
Alternatively, pass a TOML file with [[tile]] records (bundle, row_start, column_start)
to check coverage of a full output tiled in two dimensions.
Factors may be Julia's 24-byte decorated records or plain column-major endpoint pairs.
This audits the producer's serialization. Lean separately checks the theorem.
"""
import argparse
import math
import mmap
import re
from fractions import Fraction
from pathlib import Path
import tomllib

import numpy as np


def require(condition, message):
    if not condition:
        raise ValueError(message)


def one(pattern, text):
    m = re.search(pattern, text, re.MULTILINE)
    require(m is not None, f"missing generated declaration matching {pattern}")
    return m


def data_matrix(directory, name, shape):
    plain = directory / (name + ".f64le")
    path, fields = (plain, 2) if plain.is_file() else (directory / (name + ".decorated"), 3)
    require(path.stat().st_size == math.prod(shape) * fields * 8, f"wrong input length: {path}")
    return np.memmap(path, dtype="<f8", mode="r").reshape(shape[1], shape[0],
                                                          fields).transpose(1, 0, 2)[:, :, :2]


WORD = r'(?:\(\(?word_at% "[^"]+" \d+ \d+\)? : ℕ\)|\(-\(\(\(word_at% "[^"]+" \d+ \d+\) : ℕ\) : ℤ\)\)|\(-0x[0-9a-f]+\)|0x[0-9a-f]+|\d+)'

OUTPUT_WORD = rf'(?:\((?:spreadOutput|signedOutput) {WORD}\)|{WORD})'


def integer(text, directory):
    match = re.search(r'word_at% "([^"/]+)" (\d+) (\d+)', text)
    if match:
        name, offset, size = match.groups()
        with (directory / name).open("rb") as file:
            file.seek(int(offset))
            buf = file.read(int(size))
        require(len(buf) == int(size), "truncated numeral")
        z = int.from_bytes(buf, "big")
        return -z if text.lstrip().startswith("(-") else z
    return int(text.strip("()"), 0)


def radix_ones(count, stride):
    """The integer with a one in each of count radix-2^stride positions."""
    return ((1 << (count * stride)) - 1) // ((1 << stride) - 1)


def lanes(z, count, stride):
    """Decode each little-endian radix coefficient, including nibble-aligned strides."""
    require(z >= 0 and z.bit_length() <= count * stride and stride % 4 == 0, "invalid packed word")
    buf = np.frombuffer(z.to_bytes((count * stride + 7) // 8, "little"), np.uint8)
    nib = np.empty(2 * len(buf), np.uint8)
    nib[::2], nib[1::2] = buf & 15, buf >> 4
    fields = nib[:count * (stride // 4)].reshape(count, stride // 4)
    if fields.shape[1] > 15 and np.any(fields[:, 15:]):
        return np.array([sum(int(x) << (4 * i) for i, x in enumerate(row) if x) for row in fields],
                        dtype=object)
    out = np.zeros(count, np.int64)
    for i in range(min(fields.shape[1], 15) - 1, -1, -1):
        out = (out << 4) + fields[:, i]
    return out


def gap_tables(bundle, module, wrapper, label, dims):
    m = one(
        rf'private noncomputable def gaps{label} := DirectedGrid.grouped (\d+) (\d+) (\d+) #\[(.*)\]$',
        wrapper)
    rows, cols, height = map(int, m.groups()[:3])
    require((rows, cols) == dims and height > 0, f"{label}: incompatible gap shape")
    parts = re.findall(r'⟨("[^"]*"|\w+),(\d+),(\d+),CenterRadius.word7⟩', m[4])
    require(len(parts) == (rows + height - 1) // height, f"{label}: incomplete gap groups")
    loaded = []
    for idx, (tag, d, den) in enumerate(parts):
        d, den = int(d), int(den)
        require(den > 0 and den & (den - 1) == 0, f"{label}: expected a dyadic gap denominator")
        if tag == '""':
            require(d == 0 and den == 1, f"{label}: malformed empty gap")
            loaded.append((None, 0))
            continue
        require(tag == f"{label}Gaps{idx+1}" and d > 0, f"{label}: reordered gap group")
        filename = tag + ".a7"
        decl = bundle / f"{module}{tag}.lean"
        mr = min(height, rows - idx * height)
        length = mr * cols * 2 * d
        require(
            f'def {tag} : String := ascii_payload% {length} (include_str "{filename}")'
            in decl.read_text(), f"{label}: invalid gap binding")
        raw = np.memmap(bundle / filename, dtype=np.uint8, mode="r")
        require(len(raw) == mr * cols * 2 * d, f"{label}: incorrect gap size")
        loaded.append((raw.reshape(mr, cols, 2, d), den.bit_length() - 1))
    return height, loaded


def release_pages(*arrays):
    """Drop this process's consumed read-only mappings; the source files stay intact."""
    flag = getattr(mmap, "MADV_DONTNEED", None)
    if flag is not None:
        for array in arrays:
            mapping = getattr(array, "_mmap", None)
            if mapping is not None and hasattr(mapping, "madvise"):
                mapping.madvise(flag)


def compare_row(original, lo, hi, scale, table, i, inward, label):
    height, groups = table
    group, exponent = groups[i // height]
    b = scale.bit_length() - 1
    require(scale == 1 << b and np.isfinite(original).all(), f"{label}: invalid scale or input")
    # With ordered source endpoints and nonnegative corrections, neither
    # the min nor the max in DirectedGrid.inset changes the reconstructed pair.
    require(np.all(original[:, 0] <= original[:, 1]), f"{label}: inverted original interval")
    z = np.stack([lo, hi], axis=1)
    if group is None:
        gaps = np.zeros(original.shape, dtype=np.int64)
        exponent = b
    else:
        digits = group[i % height]
        require(not np.any(digits >= 128), f"{label}: invalid base-128 digit")
        dtype = object if digits.shape[-1] > 8 else np.int64
        gaps = np.zeros(original.shape, dtype=dtype)
        for k in range(digits.shape[-1]):
            gaps = (gaps << 7) + digits[:, :, k]
    # Expected directed integers and gaps. frexp gives exact binary64 mantissas.
    # The vectorized path only takes integer conversions proven exact below.
    vals = np.ldexp(original, b)
    lo_func, hi_func = (np.ceil, np.floor) if inward else (np.floor, np.ceil)
    rounded = np.stack([lo_func(vals[:, 0]), hi_func(vals[:, 1])], axis=1)
    mant, e = np.frexp(original)
    sig = np.ldexp(mant, 53).astype(np.int64)
    power = e.astype(np.int64) - 53 + exponent
    diff = exponent - b
    if (0 <= diff <= 61 and z.dtype != object and np.max(np.abs(rounded)) < 2**53
            and gaps.dtype != object):
        require(np.array_equal(rounded.astype(np.int64), z), f"{label}: incorrect grid endpoints")
        # Only the low diff bits are needed. Right shifts must discard only zeros.
        sh = np.minimum(np.maximum(-power, 0), 63)
        uns = sig.view(np.uint64)
        remainder = uns & ((np.uint64(1) << sh.astype(np.uint64)) - np.uint64(1))
        require(not np.any(remainder), f"{label}: gap denominator does not represent the original value")
        left = np.minimum(np.maximum(power, 0), 64).astype(np.uint64)
        scaled = np.where(power >= 0, uns << left, (sig >> sh).view(np.uint64))
        if inward:
            scaled[:, 0] = np.uint64(0) - scaled[:, 0]
        else:
            scaled[:, 1] = np.uint64(0) - scaled[:, 1]
        expected = scaled & np.uint64((1 << diff) - 1)
        require(np.array_equal(gaps, expected), f"{label}: incorrect rational corrections")
    else:
        # This also covers binary64 subnormals with thousand-bit denominators.
        for j in range(len(original)):
            for side in (0, 1):
                val = Fraction.from_float(float(original[j, side]))
                n = int(z[j, side])
                unit = Fraction(n, scale)
                gap = Fraction(int(gaps[j, side]), 1 << exponent)
                positive = (side == 1) == inward
                require((unit + gap if positive else unit - gap) == val,
                        f"{label}: exact endpoint mismatch")

    if group is not None and (i % height) + 1 == len(group):
        release_pages(group)


def audit(bundle, inputs, shape, starts, channels=None, transforms=False):
    wrappers = [
        p for p in bundle.glob("*.lean")
        if p.read_bytes().find(b"def gapsA := DirectedGrid.grouped") >= 0
    ]
    require(len(wrappers) == 1, "expected one DirectedGrid convolution wrapper per bundle")
    wrap = wrappers[0].read_text()
    core = wrappers[0].stem + "Core"
    const = (bundle / (core + "Constants.lean")).read_text()
    root = (bundle / (core + ".lean")).read_text()
    statement = r'theorem result \(X : Family inputA\) \(Y : Family inputB\) : Encloses output \(X\.val\s*\*\s*Y\.val\) :='
    require(
        re.search(statement, wrap) is not None and re.search(statement, root) is not None,
        "expected a universal real matrix-product enclosure")
    namespace = one(r'^namespace ([\w.]+)$', wrap)[1] + "Core"
    for name, word, label in (("inputA", "inset", "A"), ("inputB", "inset", "B"), ("output", "outset",
                                                                                   "C")):
        require(f"def {name} := DirectedGrid.{word} {namespace}.{name} gaps{label}\n" in wrap,
                f"wrong final {name} binding")
    G, K, p, w = map(
        int,
        one(r'def radix : ConvolutionCertificate.Constants (\d+) (\d+) (\d+) (\d+) ', const).groups())
    m = int(one(r'private def rows : Rows (\d+) ', root)[1])
    n = G * K
    da = int(one(r'^def inputA := .*ConvolutionEnclosure\.lhs .*rows\) (\d+)$', root)[1])
    db = int(one(r'^def inputB := .*ConvolutionEnclosure\.rhs bank\.blocks\) (\d+)$', root)[1])
    require(
        re.search(rf'^def output := .*ConvolutionEnclosure\.out .*rows\) \({da}\*{db}\)$', root,
                  re.MULTILINE), "wrong output denominator")
    offsets, masks = {}, {}
    for x, cfg, inner, cols, stride in (("a", "sourceCfg", 0, n, w), ("b", "blockCfg", 0, p * K, w),
                                        ("c", "cfg", n, p, w * K)):
        width = int(one(rf'def {cfg} : Config {inner} {cols} := ⟨(\d+),', const)[1]) + 1
        require(width == stride, f"wrong {cfg} radix")
        match = one(rf'def {x}Layout : Bulk.Layout {cfg} {cfg}\.c := ⟨(\d+),(\d+),({WORD}),', const)
        bits, offsets[x] = int(match[1]), int(match[2])
        require(0 < bits <= stride, f"wrong {x} field width")
        masks[x] = integer(match[3], bundle)
        require(masks[x] == ((1 << bits) - 1) * radix_ones(cols, stride),
                f"incorrect field mask for {x}")
    arr = []
    for key, dim, start in (("A", (shape[0], shape[1]), (starts[0], starts[1])),
                            ("B", (shape[1], shape[2]), (starts[1], starts[2])),
                            ("C", (shape[0], shape[2]), (starts[0], starts[2]))):
        v = data_matrix(inputs, key, dim)
        nr, nc = {"A": (m, n), "B": (n, p), "C": (m, p)}[key]
        r, c = start
        require(r >= 0 and c >= 0 and r + nr <= dim[0] and c + nc <= dim[1],
                "tile extends outside the original matrices")
        arr.append(v[r:r + nr, c:c + nc])
    tables = [gap_tables(bundle, wrappers[0].stem, wrap, key, v.shape[:2]) for key, v in zip("ABC", arr)]
    names = ("mid_mid", "diff_diff", "mag_rad", "rad_mag")
    zs = None
    if channels:
        meta = tomllib.loads((channels / "channels.toml").read_text())
        cm, cn, cp = (meta[k] for k in ("rows", "inner", "columns"))
        require(cn == n and (1 << meta["fraction_bits"]) == da == db,
                "channel dimensions or grid mismatch")
        panel = (cm, cp) == (m, p)
        rr, cc = (0, 0) if panel else (starts[0], starts[2])
        require(rr + m <= cm and cc + p <= cp, "channel tile out of range")
        zs = []
        for name in names:
            ds = np.memmap(channels / (name + ".i64le"), dtype="<i8", mode="r").reshape(cm, cp)
            zs.append(ds[rr:rr + m, cc:cc + p])
    bias_a, bias_b, peak_abs = map(int,
                                   one(r'def radix : [^\n]+ := ⟨(\d+),(\d+),(\d+),', const).groups())
    rhs_ones = radix_ones(p * K, w) if transforms else None
    sparse_ones = radix_ones(p, w * K)

    steps = []
    compact_width = 0
    if "def compactWidth" in const:
        compact_width = int(one(r'def compactWidth : ℕ := (\d+)$', const)[1])
        count = 1 << (p - 1).bit_length()
        stride = w * K
        require(compact_width > 0 and stride >= 2 * compact_width, "invalid output expansion dimensions")
        decl = one(r'def spreadSteps : List \(ℕ × ℕ\) := \[\n([\s\S]*?)\n\]', const)[1]
        h = count // 2
        for line in decl.splitlines():
            match = one(rf'^\s*\((\d+), ({WORD})\),?$', line)
            shift, mask = int(match[1]), integer(match[2], bundle)
            require(h > 0, "too many scatter stages")
            expected = ((1 << (compact_width * h)) - 1) * radix_ones(count // h, stride * h)
            require(shift == (stride - compact_width) * h and mask == expected,
                    "incorrect scatter mask")
            steps.append((shift, mask))
            h //= 2
        require(
            h == 0 and "spreadSteps.foldl (fun y s => (y ||| (y <<< s.1)) &&& s.2) x" in const
            and "(spreadOutput x : ℤ) - (radix.H : ℤ)*cfg.ones" in const, "incorrect scatter expansion")

    def output_integer(token):
        call = re.fullmatch(rf'\((spreadOutput|signedOutput) ({WORD})\)', token)
        if call is None:
            return integer(token, bundle)
        require(steps, "missing expansion table")
        z = integer(call[2], bundle)
        require(z >= 0 and z.bit_length() <= compact_width * p, "incorrect compact word length")
        for shift, mask in steps:
            z = (z | (z << shift)) & mask
        if call[1] == "signedOutput":
            z -= peak_abs * sparse_ones
        return z

    modulus = None
    if "def natModulus" in const:
        m_mod = one(r'def natModulus : ℕ := \(\(2:ℕ\)\^(\d+)\)\^(\d+)$', const)
        require(int(m_mod[1]) == w and int(m_mod[2]) == p * K, "incorrect natural convolution modulus")
        modulus = 1 << (w * p * K)

    def right_score(text, ch, g):
        name = f"{ch}_{g}"
        rhs = one(rf'^private def q{name} : ℤ := (.*)$', text)[1]
        if modulus is None:
            require(re.fullmatch(WORD, rhs), "malformed signed right-hand word")
            return integer(rhs, bundle)
        n_ref = f"n{name}"
        raw = integer(one(rf'^private def {n_ref} : ℕ := ({WORD})$', text)[1], bundle)
        require(0 <= raw < modulus, "invalid natural residue")
        base = rf'\({n_ref} : ℤ\)'
        if re.fullmatch(base, rhs):
            quotient = 0
        elif re.fullmatch(base + r' - natModulus', rhs):
            quotient = -1
        else:
            quotient = int(one('^' + base + r' \+ \((-?\d+) : ℤ\)\*natModulus$', rhs)[1])
        return raw + quotient * modulus

    def ordered(prefix):
        modules = sorted(bundle.glob(core + prefix + "[0-9]*.lean"),
                         key=lambda f: int(f.stem.split(prefix)[-1]))
        require([int(f.stem.split(prefix)[-1]) for f in modules] == list(range(1,
                                                                               len(modules) + 1)),
                "nonconsecutive row modules")
        suffix = "Right" if prefix == "RightGroup" else ""
        name = "bank" if suffix else "rows"
        assembly = (bundle / (core + suffix + ".lean")).read_text()
        line = one(rf'(?:private )?def {name} : .+ := (.+)$', assembly)[1]
        require(
            re.findall(prefix + r"[0-9]+", line) == [m.stem[len(core):] for m in modules],
            f"incorrect {name} assembly order")
        return modules

    def read_pair(line, constructor, layout):
        m = one(rf'{constructor} {layout}Layout ({OUTPUT_WORD}) ({OUTPUT_WORD}) _', line)
        words = [output_integer(x) for x in m.groups()]
        require(all(z >= 0 and z & masks[layout] == z for z in words),
                f"{layout}: field exceeds its width")
        return words

    rowcount = 0
    for f in ordered("RowGroup"):
        text = f.read_text()
        ids = [int(i) for i in re.findall(r'private def a(\d+) : RightRow ', text)]
        require(ids == list(range(1 + rowcount, 1 + rowcount + len(ids))), "reordered left rows")
        collected = one(r'def RowGroup\d+ : Rows .* := ⟨\[([^\]]*)\],rfl⟩', text)[1]
        require(collected.split(",") == [f"row{i}" for i in ids], "incorrect order of output rows")
        for i in ids:
            require(f"Row cfg cfg.a bank.blocks := ⟨a{i},c{i},z{i},by" in text,
                    f"row {i} associates the wrong original endpoints or channels")
            for label, pat, ctor, layout, total, stride, den, idx in (("A", "a", "Bulk.right", "a", n, w,
                                                                       da, 0),
                                                                      ("C", "c", "Bulk.scored", "c", p,
                                                                       w * K, da * db, 2)):
                line = one(rf'^private def {pat}{i} : .+$', text)[0]
                a, b = read_pair(line, ctor, layout)
                lo = lanes(a, total, stride) - offsets[layout]
                hi = lo + lanes(b, total, stride)
                compare_row(arr[idx][i - 1], lo, hi, den, tables[idx], i - 1, idx == 2,
                            f"{label} row {i}")
                if transforms and label == "A":
                    lines = one(
                        rf'private def src{i} : PackedSeparable.Channel → ℕ\n((?:  \| .*\n){{4}})',
                        text)[1].splitlines()
                    coeffs = (lo + hi, np.abs(hi) - np.abs(lo), np.abs(hi) + np.abs(lo), hi - lo)
                    for line, tag, z in zip(lines, ("mid", "magDiff", "magSum", "rad"), coeffs):
                        word = integer(one(rf'\.{tag} => ({WORD})$', line)[1], bundle)
                        require(np.array_equal(lanes(word, n, w) - bias_a, z),
                                f"wrong source {tag} at row {i}")
            if zs is not None:
                lines = one(rf'private def z{i} : PackedSeparable.Channel → ℤ\n((?:  \| .*\n){{4}})',
                            text)[1].splitlines()
                for h, (line, ch) in enumerate(zip(lines, ("mid", "magDiff", "magSum", "rad"))):
                    expected = output_integer(one(rf'\.{ch} => ({OUTPUT_WORD})$', line)[1])
                    actual = lanes(expected + peak_abs * sparse_ones, p, w * K) - peak_abs
                    require(np.array_equal(actual, zs[h][i - 1]), f"wrong {ch} channel row {i}")
            if i % 128 == 0:
                release_pages(arr[0], arr[2], *(zs or []))
        rowcount += len(ids)
    require(rowcount == m, "incomplete A or C")
    release_pages(arr[0], arr[2], *(zs or []))
    blocks = 0
    for f in ordered("RightGroup"):
        text = f.read_text()
        ids = [int(i) for i in re.findall(r'private def r(\d+) : RightRow ', text)]
        require(ids == list(range(blocks + 1, blocks + 1 + len(ids))), "reordered right groups")
        collected = one(r'blocks := ⟨\[([^\]]*)\],rfl⟩', text)[1]
        require(collected.split(",") == [f"r{i}" for i in ids], "incorrect right block assembly")
        if transforms:
            for ch, tag in enumerate(("mid", "magDiff", "magSum", "rad"), 1):
                collected = one(rf'\| \.{tag} => ⟨\[([^\]]*)\],rfl⟩', text)[1]
                require(
                    collected.split(",") == [f"q{ch}_{g}" for g in ids], "incorrect channel-bank order")
        for g in ids:
            line = one(rf'^private def r{g} : .+$', text)[0]
            a, b = read_pair(line, "Bulk.right", "b")
            rawlo = lanes(a, p * K, w) - offsets["b"]
            rawhi = rawlo + lanes(b, p * K, w)
            if transforms:
                coeffs = (rawlo + rawhi, np.abs(rawhi) - np.abs(rawlo), rawhi - rawlo,
                          np.abs(rawlo) + np.abs(rawhi))
                for ch, z in enumerate(coeffs, 1):
                    word = right_score(text, ch, g) + bias_b * rhs_ones
                    require(np.array_equal(lanes(word, p * K, w) - bias_b, z),
                            f"wrong right transform {ch}, block {g}")
            lo, hi = rawlo.reshape(p, K).T[::-1], rawhi.reshape(p, K).T[::-1]
            for k in range(K):
                i = (g - 1) * K + k
                compare_row(arr[1][i], lo[k], hi[k], db, tables[1], i, False, f"B row {i+1}")
                if (i + 1) % 128 == 0:
                    release_pages(arr[1])
        blocks += len(ids)
    require(blocks == G, "incomplete B")
    print(f"A {m}x{n}, B {n}x{p}, C {m}x{p}: {2*(m*n+n*p+m*p)} exact original endpoints checked; K={K}.")
    if zs is not None:
        print(f"All {4*m*p} signed witness entries agree with their source files.")
    if transforms:
        print(f"All {4*(m*n+n*p)} transformed factor coefficients agree with their input intervals.")
    return m, n, p


def audit_tiles(manifest, inputs, shape, channels, transforms):
    """A TOML manifest lists [[tile]] tables with bundle, row_start and column_start."""
    tiles = tomllib.loads(manifest.read_text())["tile"]
    rectangles = []
    for tile in tiles:
        r, c = int(tile["row_start"]) - 1, int(tile["column_start"]) - 1
        local = manifest.parent / tile["bundle"]
        ch = manifest.parent / tile["channels"] if "channels" in tile else channels
        m, n, p = audit(local, inputs, shape, (r, 0, c), ch, transforms)
        require(n == shape[1], "a tile skips part of the inner dimension")
        rectangles.append((r, r + m, c, c + p))
    boundaries = sorted({0, shape[0]} | {v for rect in rectangles for v in rect[:2]})
    for r in boundaries[:-1]:
        intervals = sorted((left, right) for top, end, left, right in rectangles if top <= r < end)
        cursor = 0
        for left, right in intervals:
            require(left == cursor, f"gap or overlap at original row {r+1}, column {cursor+1}")
            cursor = right
        require(cursor == shape[2], f"uncovered columns at original row {r+1}")
    print(
        f"All {shape[0]*shape[2]} output cells are covered once by {len(tiles)} full-inner-dimension tiles."
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("bundle", type=Path)
    ap.add_argument("inputs", type=Path)
    ap.add_argument("--shape", nargs=3, type=int, required=True, metavar=("M", "N", "P"))
    for key in ("row", "inner", "column"):
        ap.add_argument(f"--{key}-start", type=int, default=1)
    ap.add_argument("--channels", type=Path)
    ap.add_argument("--transforms",
                    action="store_true",
                    help="also audit the four transformed factor channels")
    opts = ap.parse_args()
    starts = (opts.row_start - 1, opts.inner_start - 1, opts.column_start - 1)
    if opts.bundle.is_dir():
        audit(opts.bundle, opts.inputs, opts.shape, starts, opts.channels, opts.transforms)
    else:
        require(starts == (0, 0, 0), "a tile manifest supplies its own one-based offsets")
        audit_tiles(opts.bundle, opts.inputs, opts.shape, opts.channels, opts.transforms)
