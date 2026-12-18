"""Offline integrity checks on the recorded sizes, trials and theorem audits."""

import unittest
from copy import deepcopy

from report import PUBLISHED, read, render, slope, validate


class TestCovers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = read(PUBLISHED / "study.json")

    def test_published(self):
        self.assertEqual(self.data["max_order"], 4096)
        self.assertEqual(render(self.data), (PUBLISHED / "tables.md").read_text())
        pilots = read(PUBLISHED / "pilots.json")
        for key in ["k8-1024", "thin-2048", "thin-2048-160s"]:
            main = self.data["cases"][key.removesuffix("-160s")]
            self.assertEqual(pilots[key]["source"], main["source"])
            self.assertEqual(pilots[key]["decode"], main["decode"])

    def test_fit(self):
        self.assertAlmostEqual(slope([(n, 5 * n**2) for n in (8, 16, 32)]), 2)

    def test_reject_changes(self):
        for edit in [
            lambda r: r["decode"].update(endpoints=1),
            lambda r: r["decode"].update(rhs_bits=1),
            lambda r: r["producer"]["inputs"].update(C="other"),
            lambda r: r["runs"].pop(),
            lambda r: r["runs"][0].update(source="other"),
            lambda r: r["runs"][0].update(axioms=[]),
            lambda r: r["runs"][0]["profile_s"].update({"type checking": 0}),
            lambda r: r["runs"][0]["replay"].update(status="timeout"),
        ]:
            data = deepcopy(self.data)
            edit(data["cases"]["thin-1024"])
            with self.assertRaises(ValueError):
                validate(data)


if __name__ == "__main__":
    unittest.main()
