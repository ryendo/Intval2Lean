# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
"""Generate integer comparison spaces. Lean re-evaluates every cell, without trusting SciPy."""

import argparse
from pathlib import Path

from p1 import EXAMPLES, matrices, small
from scipy import linalg as la


def vec(z):
    return "(![" + ", ".join(str(i) for i in z) + "])"


def generate(T, n, digits=10, lumped=False):
    if type(digits) != int or digits < 0:
        raise ValueError("nonnegative integer precision required")
    if n < 4:
        raise ValueError("need n >= 4 for three levels")
    A, B, D = T.ints()
    if T.scale != 1:
        raise ValueError("Lean certificates use unit horizontal base")
    if lumped:
        K, M = matrices(T, n, True)
        vals, V = la.eigh(K.toarray(), M.toarray())
    else:
        vals, V = small(T, n)
    N = len(vals)
    S = 10**digits
    # Scale & round. Test spaces and endpoints are just proposals.
    W = [[round(float(x) * 10**15) for x in row] for row in V.T]
    src = f"""import Intval2Lean.Structured.Elements
import Intval2Lean.Audit
import Mathlib.Data.Fin.VecNotation
namespace Intval2Lean.Structured.Example
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def m : Mesh := ⟨{n}, {A}, {B}, {D}⟩
"""
    for i, row in enumerate(W):
        src += f"def v{i} : Fin {N} → ℤ := {vec(row)}\n"
    for j, value in enumerate(vals[:3], 1):
        l, h = round(value * S) - 2, round(value * S) + 2
        r = N + 1 - j
        P = vec(f"v{i}" for i in range(j - 1, N))
        Qv = vec(f"v{i}" for i in range(j))
        src += f"""
theorem bound{j} :
    ({l}:ℝ)/{S} ≤ eig m {j} ∧ eig m {j} ≤ ({h}:ℝ)/{S} := by
  have h := certified (r:={r}) m {j} (by decide) {l} {h} {S} (by decide)
    {P} {Qv} (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h
#intval2lean_check bound{j}
"""
    if lumped:
        src = (
            src.replace(
                "import Intval2Lean.Structured.Elements", "import Intval2Lean.Structured.Lumped"
            )
            .replace("certified (r:=", "certified_lumped (r:=")
            .replace("eig m", "lumpEig m")
        )
    return src + "end Intval2Lean.Structured.Example\n"


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("case", choices=list(EXAMPLES))
    p.add_argument("n", type=int)
    p.add_argument("--lumped", action="store_true")
    p.add_argument("--digits", type=int, default=10)
    p.add_argument("--dest", type=Path, required=True)
    a = p.parse_args()
    with a.dest.open("x") as out:
        out.write(generate(EXAMPLES[a.case], a.n, a.digits, a.lumped))
