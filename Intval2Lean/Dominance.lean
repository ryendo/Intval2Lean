import Intval2Lean.Positivity
import Intval2Lean.Labels

namespace Intval2Lean.Quad

abbrev Dominates {n} (P : Boxes n n) :=
  ∀ i, (∑ j ∈ Finset.univ.erase i, (P i j).mag) ≤ (P i i).lo

private theorem zero_ldl {n} {P : Boxes n n} (h : Dominates P) :
    LDLCheck P 0 (fun _ => 0) := by
  constructor
  · simp
  · intro i
    simpa [gramCenter, errorBox, Box.mag] using h i

theorem dominant_psd {n} {p : Boxes n n} (h : Dominates p)
    {A : Reals n n} (ha : Encloses p A) (symm : A.IsHermitian) : A.PosSemidef :=
  ldl_psd 0 (fun _ => 0) (zero_ldl h) ha symm

theorem dominant_pd {n} {p : Boxes n n} (q : ℚ) (hq : 0 < q)
    (h : Dominates (subtractMargin p q)) {A : Reals n n}
    (ha : Encloses p A) (symm : A.IsHermitian) : A.PosDef :=
  pd_of_margin q hq 0 (fun _ => 0) (zero_ldl h) ha symm

theorem dominant_margin {n} {p : Boxes n n} (q : ℚ)
    (h : Dominates (subtractMargin p q)) {A : Reals n n}
    (ha : Encloses p A) (symm : A.IsHermitian) : (A - (q : ℝ) • 1).PosSemidef :=
  ldl_margin q 0 (fun _ => 0) (zero_ldl h) ha symm

structure DiagonalBound (q : ℚ) where
  box : Box
  valid : box.lo ≤ box.hi
  lower : q ≤ box.lo

def diagonalInput {n q} (v : Fin n → DiagonalBound q) : Boxes n n :=
  diagBoxes (fun i => (v i).box)

theorem diagonalValid {n q} (v : Fin n → DiagonalBound q) : Valid (diagonalInput v) :=
  valid_diagonal (fun i => (v i).valid)

private theorem diagonal_eq {n q} (v : Fin n → DiagonalBound q) (A : Family (diagonalInput v)) :
    A.val = Matrix.diagonal (fun i => A.val i i) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp
  · have hz : zeroBox.Holds (A.val i j) := by simpa [diagonalInput,diagBoxes,h] using A.property i j
    simpa [Matrix.diagonal_apply_ne _ h] using
      (le_antisymm (by simpa [zeroBox] using hz.2) (by simpa [zeroBox] using hz.1) : A.val i j = 0)

private theorem diagonal_lower {n q} (v : Fin n → DiagonalBound q) (A : Family (diagonalInput v))
    (i : Fin n) : (q : ℝ) ≤ A.val i i := by
  have h : (v i).box.Holds (A.val i i) := by simpa [diagonalInput,diagBoxes] using A.property i i
  exact (by exact_mod_cast (v i).lower : (q : ℝ) ≤ (v i).box.lo).trans h.1

theorem diagonal_psd {n} (v : Fin n → DiagonalBound 0) (A : Family (diagonalInput v))
    (_symm : A.val.IsHermitian) : A.val.PosSemidef := by
  rw [diagonal_eq v A]
  exact Matrix.PosSemidef.diagonal (fun i => by simpa using diagonal_lower v A i)

theorem diagonal_pd {n q} (v : Fin n → DiagonalBound q) (hq : 0 < q) (A : Family (diagonalInput v))
    (_symm : A.val.IsHermitian) : A.val.PosDef := by
  rw [diagonal_eq v A]
  exact Matrix.PosDef.diagonal (fun i => (by exact_mod_cast hq : (0:ℝ) < q).trans_le (diagonal_lower v A i))

theorem diagonal_margin {n q} (v : Fin n → DiagonalBound q) (A : Family (diagonalInput v))
    (_symm : A.val.IsHermitian) :
    (A.val - (q : ℝ) • 1).PosSemidef := by
  rw [diagonal_eq v A, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
  exact Matrix.PosSemidef.diagonal (fun i => sub_nonneg.mpr (diagonal_lower v A i))

end Intval2Lean.Quad
