/- Copyright 2026 Cavallina formalization contributors. Apache-2.0.
Adapted for the Intval2Lean namespace and pinned Lean toolchain. -/
import Intval2Lean.Structured.Error

set_option autoImplicit false
/- Verification of an indexed enclosure with a shared outer spectral cut.
The assumptions are inequalities of quadratic forms, not eigenvector hypotheses. -/
namespace Intval2Lean.Structured.Joint
noncomputable section
variable {n k j r : ℕ}

/-- Complete the residual square with a diagonal minorant of the mass. -/
theorem scalar_square (d v z : ℝ) (hd : 0 < d) :
    0 ≤ d*v^2 + 2*z*v + z^2/d := by
  apply nonneg_of_mul_nonneg_right _ hd
  linarith only [sq_nonneg (d*v+z),div_mul_cancel₀ (z^2) hd.ne']

/-- Check a shifted residual by completing squares at the nodes.
V is c*x plus the linear combination of the trial columns multiplied by
(θ-σᵢ), and Z is the negative unshifted residual. -/
theorem square_bound (D V Z : Vec n) (hd : ∀ i, 0 < D i)
    (m : ℝ) (hm : ∑ i, D i*(V i)^2 ≤ m) :
    0 ≤ m + 2*(∑ i, Z i*V i) + ∑ i, Z i^2/D i := by
  have hh := Finset.sum_nonneg (s:=Finset.univ)
    (fun i _ => scalar_square (D i) (V i) (Z i) (hd i))
  simp only [Finset.sum_add_distrib, mul_assoc,← Finset.mul_sum] at hh
  linarith only [hm,hh]

/-- Q records the k eliminated negative coordinates. U majorizes
the squared dual mass norm on the upper part of the trial space.
The condition on the cross term is stated in completed-square form. -/
theorem enclose (K M : Vec n → ℝ) (hm : ∀ x, 0 ≤ M x) (hk : K 0 = 0) (hz : M 0 = 0)
    (lo hi θ : ℝ) (ht : lo < θ) (hd : k < j+r)
    (Q : Vec n →ₗ[ℝ] Vec k) (barrier : ∀ x, Q x = 0 → θ*M x ≤ K x)
    (X : Vec r →ₗ[ℝ] Vec n) (U : Vec r → ℝ) (h0 : U 0 = 0)
    (cross : ∀ x y,
       (θ-lo)*(θ*M x-K x) - (θ-lo)^2*M x +
       ((θ-lo)*(θ*M (X y)-K (X y))-U y) ≤
       (θ-lo)*(θ*M (x+X y)-K (x+X y)))
    (small : ∀ y, y ≠ 0 → U y < (θ-lo)*(θ*M (X y)-K (X y)))
    (Y : Vec j →ₗ[ℝ] Vec n)
    (upper : ∀ y, y ≠ 0 → K (Y y) < hi*M (Y y)) :
    lo ≤ level K M j ∧ level K M j ≤ hi := by
  have up : hi ∈ levels K M j := ⟨Y,upper⟩
  have low (t : ℝ) (h : t ∈ levels K M j) : lo ≤ t := by
    obtain ⟨F,hF⟩ := h
    by_contra! hl
    let W : (Vec j × Vec r) →ₗ[ℝ] Vec n :=
      F.comp (LinearMap.fst ℝ _ _) + X.comp (LinearMap.snd ℝ _ _)
    have hpos := sub_pos.mpr ht
    have inj : Function.Injective (Q.comp W) := by
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨x,y⟩ hxy
      change Q (F x + X y) = 0 at hxy
      have hb := mul_le_mul_of_nonneg_left (barrier _ hxy) hpos.le
      have hc := cross (F x) y
      by_cases hx : x = 0
      · subst x
        by_cases hy : y = 0
        · subst y; rfl
        simp only [map_zero,hk,hz,zero_add] at hb hc
        exfalso
        linarith only [hb,hc,small y hy]
      have he := mul_lt_mul_of_pos_left
        ((hF x hx).trans_le (mul_le_mul_of_nonneg_right hl.le (hm _))) hpos
      exfalso
      by_cases hy : y = 0
      · subst y
        simp only [map_zero,hk,hz,h0,add_zero] at hb hc
        linarith only [hb,hc,he]
      · linarith only [hb,hc,he,small y hy]
    have hdim := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod] at hdim
    simp only [Vec,Module.finrank_pi,Fintype.card_fin] at hdim
    exact hd.not_ge hdim
  exact ⟨le_csInf ⟨_,up⟩ low,csInf_le ⟨lo,fun _ h => low _ h⟩ up⟩
end
end Intval2Lean.Structured.Joint
