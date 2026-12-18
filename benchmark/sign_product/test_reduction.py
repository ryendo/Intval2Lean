import itertools
import random
import unittest
from unittest.mock import patch

import reduction as r


def square_zero(cases):
    rows = list(r.square_rows(cases))
    assert rows and all(
        len(row) == len(rows) and set(row) <= {"0", "1"} for row in rows
    )
    cols = ["".join(col) for col in zip(*rows, strict=True)]
    return r.orthogonal([int(x, 2) for x in rows], [int(x, 2) for x in cols], len(rows))


class TestReduction(unittest.TestCase):
    def test_all_two_by_two(self):
        data = list(itertools.product((-1, 0, 1), repeat=4))
        for x, y in itertools.product(data, repeat=2):
            a, b = ([list(s[:2]), list(s[2:])] for s in (x, y))
            expected = r.mm(a, b)
            w = r.produce(a, b, seed=4)
            self.assertTrue(r.verify(a, b, expected, w))
            expected[1][0] -= 1
            self.assertFalse(r.verify(a, b, expected, w))

    def test_signed_planes(self):
        rng = random.Random(46)
        for n in (1, 3, 5, 9):

            def sample(n=n):
                return [[rng.randrange(-15, 16) for _ in range(n)] for _ in range(n)]

            a, b = sample(), sample()
            out = r.mm(a, b)
            w = r.produce(a, b, 14)
            with patch.object(r, "mm", side_effect=AssertionError("generator called")):
                self.assertTrue(r.verify(a, b, out, w))
                self.assertFalse(r.verify(a, b, out, w[1:]))
                self.assertFalse(r.verify(a, b, out + [[]], w))
                self.assertFalse(r.verify(a, b, out, {}))

    def test_lean_fixture(self):
        a, b = [[1, -1], [0, 1]], [[1, 1], [1, 0]]
        c = [[0, 1], [1, 0]]
        w = r.produce(a, b, 4)
        self.assertTrue(r.verify(a, b, c, w))
        cases = r.prepare(a, b, c, w)
        self.assertEqual(len(cases), 2)
        self.assertTrue(square_zero(cases))
        self.assertEqual(cases[0][0], [[-1, -1], [0, 1]])
        self.assertEqual(cases[1][0], [[1, 0], [0, 0]])
        for case, u, h in zip(
            cases,
            [[[1, 1, 0, -1], [-1, -1, -1, 0]], [[1, 0, 0, 0], [0, 0, 0, 0]]],
            [[[-1, 1], [-1, -1], [1, 0], [0, 1]], [[1, 1], [1, -1], [1, 0], [0, 1]]],
            strict=True,
        ):
            lhs, rhs = r.factors(*case)
            self.assertEqual([[-v for v in row[2:]] for row in lhs], u)
            self.assertEqual(rhs[2:], h)
            self.assertEqual(r.encode(case)[2], 24)

        # Cancel the error in the output reconstruction. Both local products
        # are still wrong, so a verifier trusting a supplied table would fail.
        w[0][0][1][-1][1][0][0] += 2
        w[0][1][1][-1][1][0][0] -= 1
        pending = r.prepare(a, b, c, w)
        self.assertFalse(square_zero(pending))
        self.assertTrue(all(not r.orthogonal(*r.encode(case)) for case in pending))
        self.assertFalse(r.verify(a, b, c, w))

    def test_invalid(self):
        a = [[1, 1], [1, -1]]
        c = r.mm(a, a)
        for change in (
            lambda s: s[0].__setitem__(0, 3),
            lambda s: s[1].pop(),
            lambda s: s[1][0][0].__setitem__(0, 0),
            lambda s: s[1][0][1][0].__setitem__(0, True),
            lambda s: s[1][0][1][0].__setitem__(0, 1 << 30),
            lambda s: s[1][0][1][0].pop(),
        ):
            w = r.produce(a, a)
            change(w[0][0])
            self.assertFalse(r.verify(a, a, c, w))

    def test_walsh_and_signs(self):
        rng = random.Random(45)
        for n in (1, 2, 4, 8, 16):
            a = [[rng.randrange(-3, 4) for _ in range(n)] for _ in range(n)]
            for b in r.blocks(n):
                self.assertEqual(
                    r.walsh(r.walsh(a, b), b), [[b * v for v in row] for row in a]
                )
            y = [[rng.choice((-1, 0, 1)) for _ in range(n)] for _ in range(n)]
            case = a, y, [[[1] * n, a] for _ in r.blocks(n)]
            x, z = r.factors(*case)
            rows, cols, length = r.encode(case)
            got = [[length - 2 * (u ^ v).bit_count() for v in cols] for u in rows]
            self.assertEqual(got, [[4 * v for v in row] for row in r.mm(x, z)])


if __name__ == "__main__":
    unittest.main()
