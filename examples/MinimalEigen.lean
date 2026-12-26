import Intval2Lean.MinimizeEigen

-- Run with lake env lean examples/MinimalEigen.lean. No Julia input is required.
namespace ThreeSites
open Intval2Lean.Indexed Intval2Lean.Indexed.Minimize

def problem : Problem 3 where
  original := fun _ => ⟨2,2⟩
  prior := fun _ => ⟨1,2⟩
  edges := fun i => if i.val = 2 then 0 else -1
  upper := false
  threshold := 0

def keep := problem.search.getD ∅

example : problem.search = some {1} := by decide +kernel

theorem result : problem.Certified keep keep.card := by
  apply Problem.checkChain <;> decide +kernel

theorem smallest_nonnegative :
    FirstBound (representative problem.input) false 0 :=
  result.concrete

example (other : Finset (Fin 3)) (ok : problem.Pass other) : 1 ≤ other.card :=
  le_trans (by decide +kernel : 1 ≤ keep.card) (result.minimum other ok)

#intval2lean_check result
#intval2lean_check smallest_nonnegative
#print axioms result
end ThreeSites
