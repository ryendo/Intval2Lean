"""Turn the variable-step solver's rational bounds into a conditional Lean theorem."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from heat import evolve


def lit(x):
    x = Q(x)
    return f"({x.numerator} / {x.denominator} : ℚ)"


def generate(rows):
    entries = []
    for j, row in enumerate(rows, 1):
        if row["step"] != j or Q(row["dt"]) <= 0:
            raise ValueError("expected consecutive positive steps")
        factor = 1 / (1 + Q(row["dt"]) * Q(row["exact_gap"]))
        cap = lit(row["exact_upper"])
        entries.append(f"⟨{lit(factor)}, {lit(row['exact_local'])}, {cap}⟩")
    if not entries:
        raise ValueError("empty trajectory")
    steps = ",\n  ".join(entries)
    return f"""import Intval2Lean.Structured.Trajectory
import Intval2Lean.Audit
namespace Intval2Lean.Generated.Heat
open Intval2Lean.Structured.Trajectory
set_option maxRecDepth 16384
set_option maxHeartbeats 0
def plan : List Step := [
  {steps}]
def upper : ℚ := {cap}
theorem result (final : ℝ) (h : Follows 0 plan final) : final ≤ (upper : ℝ) :=
  check_sound (start := 0) (by decide +kernel) (by simp) h
#intval2lean_check result
end Intval2Lean.Generated.Heat
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, default=24)
    parser.add_argument("--steps", type=int, default=18)
    parser.add_argument("--dest", type=Path, required=True)
    args = parser.parse_args()
    source = generate(evolve(args.n, args.steps))
    with args.dest.open("x") as out:
        out.write(source)
