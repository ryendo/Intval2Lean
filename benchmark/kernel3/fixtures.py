"""Small independent dyadic controls with exact extremal endpoints."""

import random
import struct
import sys
from pathlib import Path


def generate(root, n, key):
    dest = root / "data" / str(n) / key
    dest.mkdir(parents=True)
    rng = random.Random(f"interval-{key}-{n}")
    scale = 2**18 if key == "narrow" else 16

    def box():
        a = rng.randint(1, 16)
        if key == "cross":
            return (-a, rng.randint(1, 16))
        l = a * (scale // 16)
        h = l + {"narrow": 1, "point": 0, "wide": 12}[key]
        return (l, h) if rng.randrange(2) else (-h, -l)

    a, b = [[box() for _ in range(n * n)] for _ in range(2)]

    def dot(i, j):
        l = h = 0
        for k in range(n):
            x, y = a[i + n * k]
            u, v = b[k + n * j]
            terms = (x * u, x * v, y * u, y * v)
            l += min(terms)
            h += max(terms)
        return (l, h)

    c = [dot(i, j) for j in range(n) for i in range(n)]
    for data, file, den in [(a, "A", scale), (b, "B", scale), (c, key, scale**2)]:
        with (dest / file).open("wb") as f:
            for l, h in data:
                f.write(struct.pack("<dd", l / den, h / den))


if __name__ == "__main__":
    for size, key in [
        (8, "wide"),
        (16, "narrow"),
        (16, "cross"),
        (32, "point"),
        (128, "point"),
    ]:
        generate(Path(sys.argv[1]), size, key)
