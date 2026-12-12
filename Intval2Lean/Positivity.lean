import Intval2Lean.OperatorNorm
import Intval2Lean.Range
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Eigenspace.Matrix

namespace Intval2Lean.Quad
open Matrix

def gramCenter {n} (T : Rats n n) (d : Fin n → ℚ) : Rats n n := fun i j => ∑ k, T k i * d k * T k j
def errorBox (a : Box) (q : ℚ) : Box := ⟨a.lo-q,a.hi-q⟩
def LDLCheck {n} (p : Boxes n n) (T : Rats n n) (d : Fin n → ℚ) :=
  (∀ i, 0 ≤ d i) ∧ ∀ i, (∑ j ∈ Finset.univ.erase i, (errorBox (p i j) (gramCenter T d i j)).mag) ≤
      (errorBox (p i i) (gramCenter T d i i)).lo
instance {n} (p : Boxes n n) (T : Rats n n) (d : Fin n → ℚ) : Decidable (LDLCheck p T d) :=
  @instDecidableAnd _ _ (Nat.decidableForallFin _) (Nat.decidableForallFin _)

def realFactor {n} (T : Rats n n) : Reals n n := T.map (fun q => (q:ℝ))

def signedGram {n} (T : Rats n n) (d : Fin n → ℚ) : Reals n n :=
  (realFactor T).conjTranspose * diagonal (fun i => (d i:ℝ)) * realFactor T

/-- A diagonally dominant interval residual is positive semidefinite, even for signed pivots. -/
theorem residual_psd {n} {p : Boxes n n} (T : Rats n n) (d : Fin n → ℚ)
    (ok : ∀ i, (∑ j ∈ Finset.univ.erase i, (errorBox (p i j) (gramCenter T d i j)).mag) ≤
      (errorBox (p i i) (gramCenter T d i i)).lo)
    {A : Reals n n} (ha : Encloses p A) (symm : A.IsHermitian) : (A - signedGram T d).PosSemidef := by
  let C := signedGram T d
  have ch : C.IsHermitian := isHermitian_conjTranspose_mul_mul _ (isHermitian_diagonal _)
  have coord i j : C i j = ((gramCenter T d i j : ℚ):ℝ) := by
    change (((realFactor T).conjTranspose * diagonal (fun i => (d i:ℝ))) * realFactor T) i j = _
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial,realFactor,Matrix.map_apply,gramCenter,Rat.cast_sum,Rat.cast_mul]
  let E := A-C
  have eh : E.IsHermitian := symm.sub ch
  have enclosure i j : (errorBox (p i j) (gramCenter T d i j)).Holds (E i j) := by
    change ((_:ℚ):ℝ) ≤ A i j-C i j ∧ A i j-C i j ≤ ((_:ℚ):ℝ)
    simp only [errorBox,Rat.cast_sub,coord]; exact ⟨sub_le_sub_right (ha i j).1 _,sub_le_sub_right (ha i j).2 _⟩
  have ep : E.PosSemidef := by
    rw [eh.posSemidef_iff_eigenvalues_nonneg]
    intro k
    change (0:ℝ) ≤ eh.eigenvalues k
    have mem := eh.eigenvalues_mem_spectrum_real k
    rw [← Matrix.spectrum_toLin'] at mem
    obtain ⟨i,h⟩ := eigenvalue_mem_ball (Module.End.HasEigenvalue.of_mem_spectrum mem)
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at h
    have hr := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _ =>
      (Box.absolute (s:=⟨(errorBox (p i j) _).mig,(errorBox (p i j) _).mag⟩) (enclosure i j) ⟨le_rfl,le_rfl⟩).2)
    simp only [Real.norm_eq_abs] at h
    have upper : (∑ j ∈ Finset.univ.erase i, ((errorBox (p i j) (gramCenter T d i j)).mag:ℝ)) ≤
        ((errorBox (p i i) (gramCenter T d i i)).lo:ℝ) := by exact_mod_cast ok i
    linarith [hr.trans (upper.trans (enclosure i i).1), h.1]
  exact ep

theorem ldl_psd {n} {p : Boxes n n} (T : Rats n n) (d : Fin n → ℚ) (ok : LDLCheck p T d)
    {A : Reals n n} (ha : Encloses p A) (symm : A.IsHermitian) : A.PosSemidef := by
  have dc : (diagonal fun i => (d i:ℝ)).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun i => by exact_mod_cast ok.1 i)
  have cp : (signedGram T d).PosSemidef := dc.conjTranspose_mul_mul_same (realFactor T)
  simpa using (residual_psd T d ok.2 ha symm).add cp

theorem spectral_of_psd {m n} (A : Reals m n) (u : ℚ) (hu : 0 ≤ u)
    (psd : (((u:ℝ)^2) • (1 : Reals n n) - A.transpose * A).PosSemidef) : spectralNorm A ≤ u := by
  have u0 : (0:ℝ) ≤ u := by exact_mod_cast hu
  apply ContinuousLinearMap.opNorm_le_bound _ u0
  intro x
  let v := WithLp.ofLp x
  change ‖WithLp.toLp 2 (A.mulVec v)‖ ≤ (u:ℝ)*‖x‖
  apply le_of_sq_le_sq _ (mul_nonneg u0 (norm_nonneg _))
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, mul_pow]
  have h := psd.dotProduct_mulVec_nonneg v
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    star_trivial, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  have gram : v ⬝ᵥ ((A.transpose * A) *ᵥ v) = A.mulVec v ⬝ᵥ A.mulVec v := by
    rw [← Matrix.mulVec_mulVec,dotProduct_mulVec,Matrix.vecMul_transpose]
  rw [gram] at h
  simpa [v,dotProduct,pow_two] using sub_nonneg.mp h

theorem vector_lower {m n} (A : Reals m n) (v : Fin n → ℝ) {lo : ℚ} {s : Box} {q : ℚ}
    (hv : 0 < q) (vnorm : ∑ i, (v i)^2 = (q:ℝ))
    (hs : s.Holds (∑ i, (A.mulVec v i)^2)) (ok : lo^2*q ≤ s.lo) : (lo:ℝ) ≤ spectralNorm A := by
  have op := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
  have sq := pow_le_pow_left₀ (norm_nonneg _) op 2
  simp only [mul_pow,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs] at sq
  change ∑ i, (A.mulVec v i)^2 ≤ spectralNorm A ^2 * ∑ i, (v i)^2 at sq
  rw [vnorm] at sq
  have lo : (lo:ℝ)^2*q ≤ s.lo := by exact_mod_cast ok
  have h := le_of_mul_le_mul_right (lo.trans (hs.1.trans sq)) (by exact_mod_cast hv : (0:ℝ)<q)
  exact le_of_sq_le_sq h (by simpa using spectral_nonneg A (lo:=0) (by decide))

theorem shiftedGramHermitian {m n} (A : Reals m n) (u : ℚ) :
    (((u:ℝ)^2) • (1 : Reals n n) - A.transpose*A).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.mul_apply, eq_comm, mul_comm]


theorem shift_mem {n} (b : Boxes n n) (u : ℚ)
    (h : ∀ i j, (b i j).ContainsRat (if i=j then u^2 else 0)) :
    Encloses b (((u:ℝ)^2) • (1 : Reals n n)) := by
  intro i j
  have mem := Box.holds_rat (h i j)
  by_cases eq : i=j <;> simpa [Matrix.smul_apply,Matrix.one_apply,eq] using mem

theorem point_vector {n} (b : Boxes n 1) (v : Fin n → ℚ) (h : ∀ i, (b i 0).ContainsRat (v i)) :
    Encloses b (fun i _ => (v i:ℝ)) := fun i j => by
  have eq : j=0 := Subsingleton.elim _ _
  subst j; exact Box.holds_rat (h i)

theorem point_norm {n} (v : Fin n → ℚ) (q : ℚ) (h : ∑ i, (v i)^2 = q) :
    (∑ i, (v i:ℝ)^2) = (q:ℝ) := by exact_mod_cast h

def subtractMargin {n} (p : Boxes n n) (q : ℚ) : Boxes n n :=
  fun i j => errorBox (p i j) (if i=j then q else 0)

theorem ldl_margin {n} {p : Boxes n n} (q : ℚ) (T : Rats n n) (d : Fin n → ℚ)
    (ok : LDLCheck (subtractMargin p q) T d) {A : Reals n n}
    (ha : Encloses p A) (symm : A.IsHermitian) : (A - (q : ℝ) • 1).PosSemidef := by
  rw [Matrix.smul_one_eq_diagonal]
  let D : Reals n n := Matrix.diagonal fun _ => (q:ℝ)
  have he : Encloses (subtractMargin p q) (A-D) := by
    intro i j
    have mem := ha i j
    by_cases eq : i=j
    · subst j
      simpa [subtractMargin,errorBox,Box.Holds,D] using
        And.intro (sub_le_sub_right mem.1 (q:ℝ)) (sub_le_sub_right mem.2 (q:ℝ))
    · simpa [subtractMargin,errorBox,Box.Holds,D,Matrix.diagonal_apply,eq] using mem
  exact ldl_psd T d ok he (symm.sub (Matrix.isHermitian_diagonal _))

theorem positive_of_margin {n} {A : Reals n n} (q : ℚ) (hq : 0 < q)
    (sem : (A - (q : ℝ) • 1).PosSemidef) : A.PosDef := by
  have pos : ((q : ℝ) • (1 : Reals n n)).PosDef := by
    rw [Matrix.smul_one_eq_diagonal]
    exact Matrix.PosDef.diagonal fun _ => by exact_mod_cast hq
  simpa using Matrix.PosDef.posSemidef_add sem pos

theorem pd_of_margin {n} {p : Boxes n n} (q : ℚ) (hq : 0 < q) (T : Rats n n) (d : Fin n → ℚ)
    (ok : LDLCheck (subtractMargin p q) T d) {A : Reals n n}
    (ha : Encloses p A) (symm : A.IsHermitian) : A.PosDef :=
  positive_of_margin q hq (ldl_margin q T d ok ha symm)

end Intval2Lean.Quad
