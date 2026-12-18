# Copyright 2026 Cavallina formalization contributors. Apache-2.0.
# Adapted for Intval2Lean.
import argparse
from pathlib import Path

from generate import vec
from p1 import EXAMPLES, matrices
from scipy import linalg as la


def candidate(m, n, upper):
    if n < 4 or upper <= 0 or m.scale != 1:
        raise ValueError("expected a unit base, n >= 4 and a positive integer upper bound")
    a, b, d = m.ints()
    K, M = matrices(m, n, True)
    _, F = la.eigh(K.toarray(), M.toarray())
    I = [[round(float(x) * 10**10) for x in y] for y in F.T[:3]]
    text = f"""import Intval2Lean.Structured.Lumped
import Intval2Lean.Audit
import Mathlib.Data.Fin.VecNotation
namespace Intval2Lean.Structured.Fine
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def m : Mesh := ⟨{n},{a},{b},{d}⟩
"""
    for k, x in enumerate(I):
        text += f"def v{k} : Fin {len(x)} → ℤ := {vec(x)}\n"
    text += f"""
theorem upper3 : lumpEig m 3 ≤ {upper} := by
  have h := lump_upper m 3 (by decide) {upper} 1 (by decide)
    (![v0,v1,v2]) (by decide +kernel)
  norm_num at h
  exact h
#intval2lean_check upper3
end Intval2Lean.Structured.Fine
"""
    return text


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("case", choices=list(EXAMPLES))
    p.add_argument("n", type=int)
    p.add_argument("upper", type=int)
    p.add_argument("--dest", type=Path, required=True)
    args = p.parse_args()
    with args.dest.open("x") as out:
        out.write(candidate(EXAMPLES[args.case], args.n, args.upper))
