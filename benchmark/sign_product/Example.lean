import Intval2Lean.SignSquare
import Intval2Lean.SignTranscript
import Mathlib.Tactic.FinCases

namespace Intval2Lean.SignExample

open RadixProduct SignProduct

#intval2lean_check SignSquare.inner
#intval2lean_check SignSquare.entry
#intval2lean_check SignSquare.signs
#intval2lean_check SignSquare.square_iff
#print axioms SignSquare.square_iff
#intval2lean_check SignTranscript.only_equal
#intval2lean_check SignTranscript.capacity
#print axioms SignTranscript.capacity
#intval2lean_check sign
#intval2lean_check total
#intval2lean_check decode
#intval2lean_check zero_iff
#intval2lean_check check_iff
#intval2lean_check complete
#intval2lean_check sound
#intval2lean_check recombine
#print axioms sound
#print axioms recombine

-- The two-stage example from produce(A, B, seed=4).
def A : Integers 2 2 := ![![1,-1],![0,1]]
def B : Integers 2 2 := ![![1,1],![1,0]]
def C : Integers 2 2 := ![![0,1],![1,0]]
def weights : Fin 2 → ℤ := ![1,2]
def X : Fin 2 → Integers 2 2 :=
  ![![![-1,-1],![0,1]],![![1,0],![0,0]]]
def U : Fin 2 → Integers 2 4 :=
  ![![![1,1,0,-1],![-1,-1,-1,0]],![![1,0,0,0],![0,0,0,0]]]
def W : Fin 2 → Integers 4 2 :=
  ![![![-1,1],![-1,-1],![1,0],![0,1]], ![![1,1],![1,-1],![1,0],![0,1]]]

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem result : A * B = C := by
  apply sound weights X U W (fun _ => 1) (fun _ => 1)
  · apply Matrix.ext
    have e : ∀ i j, A i j = (∑ t, weights t • X t) i j := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      intro i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    exact e
  · apply Matrix.ext
    have e : ∀ i j, C i j = (∑ t, weights t • (U t * W t)) i j := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      intro i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    exact e
  · have h : ∀ t i j,
        (left 1 1 ((X t).fromCols (-U t)) * right 1 1 (B.fromRows (W t))) i j = 0 := by
      decide +kernel
    have hx : ∀ t, Bound ((X t).fromCols (-U t)) 1 := by decide +kernel
    have hy : ∀ t, Bound (B.fromRows (W t)) 1 := by decide +kernel
    exact fun t => ⟨hx t, hy t, Matrix.ext (h t)⟩

-- A clipped unary encoding can hide an error without the bound check.
theorem clipped : bit 1 2 = bit 1 1 ∧ ¬ |(2:ℤ)| ≤ 1 := by
  constructor
  · funext u
    exact (by decide +kernel : ∀ i, bit 1 2 i = bit 1 1 i) u
  · decide +kernel

#intval2lean_check result
#intval2lean_check clipped
#print axioms result

end Intval2Lean.SignExample
