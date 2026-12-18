import Intval2Lean.ColumnDelta
import Intval2Lean.Alphabet
import Mathlib.Tactic.FinCases

namespace Intval2Lean.AlphabetExample

def A : Boxes 2 2 := ![![⟨-1,1⟩,⟨2,3⟩],![⟨1,1⟩,⟨-2,1⟩]]
def book : Fin 2 → Box := ![⟨-1,1⟩,⟨1,2⟩]
def code : Matrix (Fin 2) (Fin 2) (Fin 2) := ![![0,1],![1,0]]
def B : Boxes 2 2 := fun k j => book (code k j)
def C (top : ℚ) : Boxes 2 2 := ![![⟨1,top⟩,⟨-5,5⟩],![⟨-5,3⟩,⟨-1,4⟩]]

def L : Fin 2 → Rats 2 2 :=
  ![![![-1,-3],![-1,-2]], ![![2,-2],![-4,1]]]
def U : Fin 2 → Rats 2 2 :=
  ![![![1,3],![1,2]], ![![6,2],![2,2]]]

theorem va : Valid A := by decide +kernel
theorem vb : Valid B := by decide +kernel

/-- All four channel equalities are checked independently of their producer. -/
theorem result (X : Family A) (Y : Family B) : Encloses (C 7) (X.val * Y.val) := by
  apply (Alphabet.certificate_iff va vb book code (fun _ _ => rfl)).mpr _ X Y
  refine ⟨L,U,?_,?_,?_⟩
  · have h : ∀ t i j : Fin 2, (Alphabet.table Box.lo A (book t) * Alphabet.mask code t) i j =
          L t i j := by
        intro t i j
        fin_cases t <;> fin_cases i <;> fin_cases j <;> decide +kernel
    exact fun t => Matrix.ext (h t)
  · have h : ∀ t i j : Fin 2, (Alphabet.table Box.hi A (book t) * Alphabet.mask code t) i j =
          U t i j := by
        intro t i j
        fin_cases t <;> fin_cases i <;> fin_cases j <;> decide +kernel
    exact fun t => Matrix.ext (h t)
  · decide +kernel

/-- The same inputs cannot fit if the first upper endpoint is reduced by one. -/
theorem sharp : ¬ (∀ X : Family A, ∀ Y : Family B, Encloses (C 6) (X.val * Y.val)) := by
  rw [Alphabet.exact_iff va vb]
  decide +kernel

#intval2lean_check result
#intval2lean_check sharp
#print axioms result
#print axioms sharp

end Intval2Lean.AlphabetExample

namespace Intval2Lean.AlphabetExample

def plan (changes : Finset (Fin 2)) : ColumnDelta.Plan 2 2 :=
  ⟨fun _ => 0, Fin.val, fun _ => changes⟩

theorem missing : ¬ ColumnDelta.Covers (plan {0}) B := by decide +kernel
theorem complete : ColumnDelta.Covers (plan {0,1}) B := by decide +kernel

theorem cycle : ¬ ColumnDelta.Covers (⟨![1,0], Fin.val, fun _ => {0,1}⟩) B := by
  decide +kernel

#intval2lean_check missing
#intval2lean_check complete
#intval2lean_check cycle

end Intval2Lean.AlphabetExample
