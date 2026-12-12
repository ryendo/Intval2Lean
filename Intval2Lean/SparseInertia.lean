import Intval2Lean.IndexedCertificate
import Intval2Lean.SymmetricIntersection

namespace Intval2Lean.Indexed
open Matrix Quad
open scoped Matrix
variable {n : ℕ}

def intersectFamily {p : Boxes n n} (X : SymmetricFamily p) :
    SymmetricFamily (symmetricIntersection p) :=
  ⟨X.val,symmetric_mem X.property.1 X.property.2,X.property.2⟩

/-- Only the coordinates of negative squares are needed. In particular a
    factor need not be invertible and can have structurally zero rows. -/
theorem neg_gram (T : Rats n n) (d : Fin n → ℚ) :
    negIndex (signedGram T d) ≤ (Finset.univ.filter (fun i => d i < 0)).card := by
  classical
  let S := Finset.univ.filter (fun i => d i < 0)
  let W := realFactor T
  obtain ⟨V, dim, hv⟩ := exists_finrank_eq_sigNeg_and_negDef (signedGram T d).toQuadraticForm'
  let L : V →ₗ[ℝ] (↥S → ℝ) := LinearMap.pi fun i : ↥S =>
    (LinearMap.proj i.val).comp (W.toLin'.comp V.subtype)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra ne
    have ha := hv x ne
    simp only [QuadraticMap.restrict_apply, _root_.neg_apply, Matrix.toQuadraticForm',
      LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply'] at ha
    let v : Fin n → ℝ := x
    change 0 < -(v ⬝ᵥ ((Wᴴ * diagonal (fun i => (d i:ℝ)) * W).mulVec v)) at ha
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial,
      vecMul_transpose] at ha
    apply (not_lt_of_ge (neg_nonpos.mpr ?_)) ha
    apply Finset.sum_nonneg
    intro i _
    rw [mulVec_diagonal]
    by_cases h : d i < 0
    · have z : (W *ᵥ v) i = 0 := congrFun hx (⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩ : ↥S)
      simp [z]
    · have h0 : 0 ≤ (d i:ℝ) := by exact_mod_cast le_of_not_gt h
      change 0 ≤ (W *ᵥ v) i * ((d i:ℝ) * (W *ᵥ v) i)
      rw [mul_left_comm]
      exact mul_nonneg h0 (mul_self_nonneg _)
  unfold negIndex
  rw [← dim]
  simpa only [Module.finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hinj

structure SparseFactor (n : ℕ) where
  support : Fin n → Finset (Fin n)
  value : Fin n → Fin n → ℚ
  pivots : Fin n → ℚ

namespace SparseFactor
def matrix (f : SparseFactor n) : Rats n n :=
  fun k i => if k ∈ f.support i then f.value i k else 0
def center (f : SparseFactor n) (i j : Fin n) : ℚ :=
  ∑ k ∈ f.support i, f.value i k * f.pivots k * f.matrix k j

theorem center_eq (f : SparseFactor n) (i j : Fin n) :
    f.center i j = gramCenter f.matrix f.pivots i j := by
  unfold center gramCenter
  rw [← Finset.sum_subset (Finset.subset_univ (f.support i))
    (show ∀ k ∈ Finset.univ, k ∉ f.support i → f.matrix k i * f.pivots k * f.matrix k j = 0 from
      fun k _ hk => by simp [matrix,hk])]
  exact Finset.sum_congr rfl (fun k hk => by simp [matrix,hk])

abbrev Check (f : SparseFactor n) (p : Boxes n n) :=
  ∀ i, (∑ j ∈ Finset.univ.erase i, (errorBox (p i j) (f.center i j)).mag) ≤
      (errorBox (p i i) (f.center i i)).lo

theorem count {p : Boxes n n} {A : Reals n n} (ha : Encloses p A) (symm : A.IsHermitian)
    (f : SparseFactor n) (budget : ℕ) (ok : f.Check p)
    (hc : (Finset.univ.filter (fun i => f.pivots i < 0)).card ≤ budget) :
    negIndex A ≤ budget :=
  (neg_le_of_psd (residual_psd f.matrix f.pivots (by simpa only [Check,center_eq] using ok) ha symm)).trans
    ((neg_gram _ _).trans hc)

theorem positive {p : Boxes n n} (B : SymmetricFamily p) (f : SparseFactor n) (q : ℚ)
    (hq : 0 < q) (ok : f.Check (subtractMargin p q)) (hd : ∀ i, 0 ≤ f.pivots i) : B.val.PosDef :=
  positive_of_margin q hq (ldl_margin q f.matrix f.pivots
    ⟨hd,by simpa only [Check,center_eq] using ok⟩ B.property.1 B.property.2)

end SparseFactor
#intval2lean_check neg_gram
#intval2lean_check SparseFactor.count
#intval2lean_check SparseFactor.positive
end Intval2Lean.Indexed
