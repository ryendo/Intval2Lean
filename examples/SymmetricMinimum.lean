import Intval2Lean.SymmetricMinimum

-- Run with lake env lean examples/SymmetricMinimum.lean.
namespace DenseThree
open Intval2Lean.Indexed Intval2Lean.Indexed.Minimize

-- All entries are 1. The prior allows each diagonal to grow to 2.
-- Pinning two diagonals leaves a null vector supported on these two sites.
def problem : SymmetricProblem 3 where
  original := fun _ => ⟨1,1⟩
  prior := fun _ => ⟨1,2⟩
  edges := fun _ _ => ⟨1,1⟩
  upper := true
  threshold := 0

def keep := problem.search.getD ∅

example : problem.search = some {0,1} := by decide +kernel

theorem result : problem.Certified keep 2 := by
  apply SymmetricProblem.bind <;> decide +kernel

theorem smallest_nonpositive :
    FirstBound (fun _ _ : Fin 3 => (1 : ℝ)) true 0 := by
  have matrix_eq : representative problem.input = fun _ _ : Fin 3 => (1 : ℝ) := by
    apply Matrix.ext
    intro i j
    simp [representative, SymmetricProblem.input, problem, full]
  rw [← matrix_eq]
  exact result.concrete

example (X : SymmetricFamily (problem.cover keep)) : FirstBound X.val true 0 :=
  result.uniform X

example (other : Finset (Fin 3)) (ok : problem.Pass other) : 2 ≤ other.card :=
  result.cost ▸ result.minimum other ok

#intval2lean_check result
#intval2lean_check smallest_nonpositive
#print axioms result
end DenseThree
