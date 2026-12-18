"""Exact integer products via sign orthogonality. Standard library only.

The producer uses random choices followed by exact tests. Verification
has no random choices. The last step still uses cubic bit work.
"""

from itertools import product
from math import isqrt
from random import Random


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def zeros(n):
    return [[0] * n for _ in range(n)]


def square(x, n, limit=None):
    require(type(x) is list and len(x) == n, "matrix")
    for row in x:
        require(type(row) is list and len(row) == n, "row")
        require(
            all(type(v) is int and (limit is None or abs(v) <= limit) for v in row),
            "entry",
        )


def peak(x):
    return max(abs(v) for row in x for v in row)


def mm(x, y):
    cols = list(zip(*y, strict=True))
    return [
        [sum(u * v for u, v in zip(row, col, strict=True)) for col in cols] for row in x
    ]


def add_scaled(z, x, a):
    for r, s in zip(z, x, strict=True):
        for j, v in enumerate(s):
            r[j] += a * v


def ceilsqrt(n):
    return isqrt(n - 1) + 1


def settings(n):
    require(n >= 1 and not n & (n - 1), "expected padded power of two")
    ell = ceilsqrt(2 * (8 * n * n).bit_length())
    return n.bit_length(), ell, 4 * ell * ell + 1


def blocks(n):
    while n:
        yield n
        n //= 2


def walsh(x, b):
    """Right multiply by n/b copies of the symmetric Sylvester matrix H_b."""
    out = [row[:] for row in x]
    for row in out:
        h = 1
        while h < b:
            for i in range(0, len(row), 2 * h):
                for j in range(i, i + h):
                    u, v = row[j], row[j + h]
                    row[j], row[j + h] = u + v, u - v
            h *= 2
    return out


def scale_columns(x, signs):
    return [[u * v for u, v in zip(row, signs, strict=True)] for row in x]


def choices(rng, n, alphabet):
    """Exhaustive fallback makes termination independent of the PRNG."""
    for _ in range(12):
        yield [rng.choice(alphabet) for _ in range(n)]
    for option in product(alphabet, repeat=n):
        yield list(option)


def split(a, b, active, rng, ell):
    n = len(a)
    indices = sorted(active)
    for signs in choices(rng, len(indices), (-1, 1)):
        if sum(signs) < 0:
            signs = [-s for s in signs]
        nxt = {k for k, s in zip(indices, signs, strict=True) if s < 0}
        digit = [0] * n
        for k, s in zip(indices, signs, strict=True):
            digit[k] = s
        x = scale_columns(a, digit)
        dot = mm(x, b)
        if peak(dot) <= ell * ceilsqrt(n):
            return digit, nxt, dot
    raise AssertionError("no balanced split")


def round_transform(r, b, rng, ell, cap):
    n = len(r)
    if b == 1:
        require(peak(r) <= cap, "last level")
        return [1] * n, r, zeros(n)
    for signs in choices(rng, n, (-1, 1)):
        z = walsh(scale_columns(r, signs), b)
        if peak(z) > ell * ceilsqrt(b) * peak(r):
            continue
        u = []
        residual = []
        for row, original in zip(z, r, strict=True):
            for draw in choices(rng, n, range(b)):
                a = [(v + t) // b for v, t in zip(row, draw, strict=True)]
                approx = scale_columns(walsh([a], b), signs)[0]
                rem = [v - y for v, y in zip(original, approx, strict=True)]
                if max(map(abs, rem)) <= ell * ceilsqrt(b):
                    u.append(a)
                    residual.append(rem)
                    break
            else:
                raise AssertionError("no rounding")
        require(peak(u) <= cap, "coefficient overflow")
        return signs, u, residual
    raise AssertionError("no diagonal")


def ternary_witness(a, b, rng):
    n = len(a)
    _, ell, cap = settings(n)
    active = set(range(n))
    stages = []
    while active:
        digit, active, r = split(a, b, active, rng, ell)
        levels = []
        for size in blocks(n):
            diag, u, r = round_transform(r, size, rng, ell, cap)
            levels.append([diag, u])
        stages.append([digit, levels])
    return stages


def planes(a):
    for k in range(max(1, peak(a).bit_length())):
        yield [[(-1 if v < 0 else 1) * ((abs(v) >> k) & 1) for v in row] for row in a]


def padded(a, n):
    return [row + [0] * (n - len(a)) for row in a] + [
        [0] * n for _ in range(n - len(a))
    ]


def inputs(a, b):
    n = len(a)
    require(n > 0, "empty input")
    square(a, n)
    square(b, n)
    m = 1 << (n - 1).bit_length()
    return list(planes(padded(a, m))), list(planes(padded(b, m)))


def produce(a, b, seed=0):
    left, right = inputs(a, b)
    rng = Random(seed)
    return [ternary_witness(x, y, rng) for x in left for y in right]


def unpack_stages(a, b, stages, weight, out):
    n = len(a)
    count, _, cap = settings(n)
    require(type(stages) is list and len(stages) <= count, "stage count")
    reconstructed = [0] * n
    pending = []
    for t, stage in enumerate(stages):
        require(type(stage) is list and len(stage) == 2, "stage")
        digit, levels = stage
        require(
            type(digit) is list
            and len(digit) == n
            and all(type(s) is int and abs(s) <= 1 for s in digit),
            "digit",
        )
        for k, s in enumerate(digit):
            reconstructed[k] += s << t
        require(type(levels) is list and len(levels) == count, "level count")
        for size, level in zip(blocks(n), levels, strict=True):
            require(type(level) is list and len(level) == 2, "level")
            diag, u = level
            require(
                type(diag) is list
                and len(diag) == n
                and all(type(s) is int and abs(s) == 1 for s in diag),
                "diagonal",
            )
            square(u, n, cap)
            add_scaled(out, scale_columns(walsh(u, size), diag), weight << t)
        pending.append((scale_columns(a, digit), b, levels))
    require(reconstructed == [1] * n, "digits do not reconstruct input")
    return pending


def prepare(a, b, c, witness):
    left, right = inputs(a, b)
    square(c, len(a))
    require(
        type(witness) is list and len(witness) == len(left) * len(right), "plane count"
    )
    m = len(left[0])
    out = zeros(m)
    pending = []
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            pending.extend(
                unpack_stages(x, y, witness[i * len(right) + j], 1 << (i + j), out)
            )
    require(out == padded(c, m), "submitted output mismatch")
    return pending


def factors(x, y, levels):
    """[X|-U_1|...] and [B;W_1;...] with W=H diag(signs)."""
    n = len(x)
    lhs = [r[:] for r in x]
    rhs = [r[:] for r in y]
    for size, (diag, u) in zip(blocks(n), levels, strict=True):
        for i in range(n):
            lhs[i].extend(-v for v in u[i])
            start = i - i % size
            row = [0] * n
            for j in range(start, start + size):
                row[j] = diag[j] * (-1 if ((i & j) % size).bit_count() % 2 else 1)
            rhs.append(row)
    return lhs, rhs


def encode(case):
    """Pack actual signs into bit strings, +1 maps to one. Right bound is one."""
    lhs, rhs = factors(*case)
    a = max(1, peak(lhs))
    require(peak(rhs) <= 1, "right bound")
    width = 4 * a
    lcode = {x: ("11" * (a + x) + "00" * (a - x)) for x in range(-a, a + 1)}
    rcode = {-1: "0" * width, 0: "10" * (2 * a), 1: "1" * width}
    rows = [int("".join(lcode[v] for v in row), 2) for row in lhs]
    cols = [int("".join(rcode[v] for v in col), 2) for col in zip(*rhs, strict=True)]
    return rows, cols, width * len(rhs)


def orthogonal(rows, cols, length):
    """Exact reference subroutine. Each bit operation scans up to length bits."""
    return all(2 * (x ^ y).bit_count() == length for x in rows for y in cols)


def verify(a, b, c, witness):
    try:
        return all(orthogonal(*encode(case)) for case in prepare(a, b, c, witness))
    except (ValueError, TypeError):
        return False


def square_rows(pending):
    """Stream one sign matrix as strings (+1 is '1'). Must follow prepare.

    Use a direct sum of three-part paths, then expand each ternary entry
    once, including the off-diagonal zero blocks. The output can be large.
    """
    jobs = [encode(case) for case in pending]
    total = sum(len(x) + d + len(y) for x, y, d in jobs)
    offset = 0
    for x, y, d in jobs:
        p = len(y)
        n = len(x)
        columns = [format(v, f"0{d}b") for v in y]
        for i in range(n + d + p):
            if i < n:
                start = offset + n
                row = format(x[i], f"0{d}b")
            elif i < n + d:
                start = offset + n + d
                row = "".join(col[i - n] for col in columns)
            else:
                start = 0
                row = ""
            mid = "".join(v * 4 for v in row)
            for empty in ("1010", "0101"):
                line = empty * start + mid + empty * (total - start - len(row))
                yield line
                yield line
        offset += n + d + p
