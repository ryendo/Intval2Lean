"""Offline consistency checks and negative tests for the frozen study."""

import struct
import unittest
from copy import deepcopy

from audit import compare, row_digits
from report import PUBLISHED, read, render, validate


class TestStudy(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = read(PUBLISHED / "study.json")

    def test_tables(self):
        validate(self.data)
        self.assertEqual(render(self.data), (PUBLISHED / "tables.md").read_text())

    def test_tampering(self):
        for corrupt in (
            lambda d: d["cases"]["old-512-ia"]["inputs"].update(ia="other"),
            lambda d: d["cases"]["new-128-ia"].update(endpoints=6 * 128 * 128 - 1),
            lambda d: d["cases"]["new-64-ia"].update(source="other"),
            lambda d: d["groups"]["main"]["new-32-ia"].pop(),
            lambda d: d["groups"]["main"]["new-128-ia"][0].update(axioms=[]),
            lambda d: d["groups"]["main"]["new-128-ia"][0].update(cpu=[-1]),
            lambda d: d["groups"]["main"]["old-64-ia"][0]["build"].update(wall_s=0),
            lambda d: d["groups"]["main"]["old-64-ia"][0]["replay"].update(
                status="exit1"
            ),
            lambda d: d["literals"]["1024"].update(words=0),
            lambda d: d["batch"][1]["batch"]["claims"].pop(),
        ):
            data = deepcopy(self.data)
            corrupt(data)
            with self.assertRaises(ValueError):
                validate(data)

    def test_endpoints(self):
        self.assertEqual(list(row_digits("0xab0031", 8, 4)), [49, 0, 171, 0])
        with self.assertRaises(ValueError):
            row_digits("0x100", 8, 1)
        raw = struct.pack("<dd", -0.5, 0.75)
        compare(raw, 1, 0, 0, -2, 3, 4)
        with self.assertRaises(ValueError):
            compare(raw, 1, 0, 0, -2, 4, 4)


if __name__ == "__main__":
    unittest.main()
