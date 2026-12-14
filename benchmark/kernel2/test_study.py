"""Offline checks for the committed report. Run from the repository root."""

import json
import unittest
from copy import deepcopy
from pathlib import Path

import publish


class StudyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((publish.OUT / "study.json").read_text())

    def test_current_report(self):
        publish.validate(self.data)
        scope = publish.read("scope")
        for filename, render in (
            ("README.md", publish.readme),
            ("docs/benchmarks.md", publish.docs),
        ):
            text = Path(filename).read_text()
            self.assertEqual(render(text, self.data, scope), text)
        self.assertEqual(
            publish.all_tables(self.data), (publish.OUT / "tables.md").read_text()
        )

    def test_reject_mismatches(self):
        for mutate in (
            lambda r: r["files"].update(ia="wrong-output"),
            lambda r: r.update(sha256="different-source"),
            lambda r: r["runs"].pop(),
            lambda r: r.update(axioms=["sorryAx"]),
            lambda r: r["runs"][0].update(build_s=0),
            lambda r: r["runs"][0].update(status="build-exit1"),
            lambda r: r.update(cpu=[-1]),
        ):
            data = deepcopy(self.data)
            mutate(data["paired"]["auto-128-ia"])
            with self.assertRaises(ValueError):
                publish.validate(data)


if __name__ == "__main__":
    unittest.main()
