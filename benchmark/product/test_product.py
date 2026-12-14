"""Check a completed local run and exercise rejection of altered evidence."""

import json
import os
import shutil
import subprocess
import sys
import unittest
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from proofs import comparison, endpoints, readback
from report import render, validate
from run import ORDERS, formula_rows, measure


class ProductTests(unittest.TestCase):
    def test_inputs_and_samples(self):
        self.assertEqual([measure(root / str(n), n) for n in ORDERS], data["numerical"])
        if data["formula"]:
            self.assertEqual(formula_rows(formula), data["formula"])

    def test_sources_objects_and_timings(self):
        validate(data)
        for r in data["proofs"] + data["audits"]:
            d = root / str(r["n"])
            m = r["module"]
            stem = (r["output"] + "_" if m == "Compare" else "") + m
            src = (d / f"{stem}.lean").read_bytes()
            self.assertEqual(sha256(src).hexdigest(), r["sha256"])
            self.assertEqual(len(src), r["source_B"])
            if r["status"] == "timeout":
                self.assertFalse((d / f"{stem}.olean").exists())
                continue
            self.assertEqual((d / f"{stem}.olean").stat().st_size, r["olean_B"])
            for stage in ("build", "replay"):
                t, rss = (d / f"{stem}-{stage}.time").read_text().split()
                self.assertEqual((float(t), int(rss)), (r[stage + "_s"], r[stage + "_rss_KiB"]))
            log = (d / f"{stem}-build.log").read_text()
            self.assertEqual(len(r["axioms"]), len(r.get("checked", [m])))
            for report in r["axioms"]:
                self.assertIn("depends on axioms: [" + report + "]", log)
            if m.endswith("Packed"):
                self.assertEqual(readback(d, m, r["output"], r["n"]), r["endpoints_compared"])

    def test_reject_changed_output(self):
        with TemporaryDirectory() as tmp:
            d = Path(tmp)
            for key in ("A", "B", "ia", "IaPacked.lean"):
                shutil.copyfile(root / "8" / key, d / key)
            readback(d, "IaPacked", "ia", 8)
            raw = bytearray((d / "ia").read_bytes())
            raw[0] ^= 1
            (d / "ia").write_bytes(raw)
            with self.assertRaisesRegex(ValueError, "endpoint mismatch"):
                readback(d, "IaPacked", "ia", 8)
            # Test the independent Lean comparison with a one-bit change to the submitted output.
            comparison(d, 8, "ia", ["IaPacked"])
            run = subprocess.run(
                ["lake", "env", "lean", str(d / "Compare.lean")],
                check=False,
                env=dict(
                    os.environ,
                    LEAN_PATH=str((root / "8").resolve()) + os.pathsep + os.getenv("LEAN_PATH", ""),
                    LEAN_NUM_THREADS="1",
                ),
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                timeout=90,
                text=True,
            )
            self.assertNotEqual(run.returncode, 0)
            self.assertIn("error: Tactic `decide`", run.stdout)
            self.assertIn("Case_IaPacked.output", run.stdout)
            (d / "ia").write_bytes(raw[:-1])
            with self.assertRaisesRegex(ValueError, "invalid size"):
                endpoints(d / "ia", 8)

    def test_refuse_unverified_tables(self):
        for mutate in [
            lambda d: d["audits"].clear(),
            lambda d: d["proofs"][0].update(axioms=["sorryAx"]),
            lambda d: d["proofs"][0].update(output="ia"),
            lambda d: d["numerical"][0]["outputs"]["ia"].update(median_s=0),
            lambda d: d["environment"].update(ia_blas_threads=8),
        ]:
            changed = deepcopy(data)
            mutate(changed)
            with self.assertRaises(ValueError):
                render(changed, root / "results.json")


if __name__ == "__main__":
    root = Path(sys.argv[1])
    data = json.loads((root / "results.json").read_text())
    if data["formula"]:
        formula = Path(sys.argv[2])
    unittest.main(argv=[sys.argv[0]])
