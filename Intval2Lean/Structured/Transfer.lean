/- Copyright 2026 Cavallina formalization contributors. Apache-2.0.
Adapted for the Intval2Lean namespace and pinned Lean toolchain. -/
import Intval2Lean.Structured.Lumped

set_option autoImplicit false
namespace Intval2Lean.Structured
variable {n j : ℕ}
private theorem nonneg_threshold (K M : Vec n → ℝ)
    (hK : ∀ x, 0 ≤ K x) (hM : ∀ x, 0 ≤ M x) (hj : 0 < j)
    (t : ℝ) (ht : t ∈ levels K M j) : 0 ≤ t := by
  obtain ⟨F,hF⟩ := ht
  have hn : (fun _ : Fin j => (1:ℝ)) ≠ 0 := by
    intro he
    exact one_ne_zero (congrFun he ⟨0,hj⟩)
  by_contra! h
  exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg h.le (hM _)).trans (hK _))) (hF _ hn)

/-- Bounds for an arbitrary change of mass form controlled by energy.
No simultaneous diagonalization or simplicity assumption. -/
theorem transfer (K M B : Vec n → ℝ) (hj : 0 < j) (hne : (levels K M j).Nonempty)
    (hK : ∀ x, 0 ≤ K x) (hM : ∀ x, 0 ≤ M x) (hB : ∀ x, 0 ≤ B x)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ x, a*(B x-M x) ≤ K x) (hu : ∀ x, K x ≤ b*(B x-M x)) :
    a*level K M j / (a + level K M j) ≤ level K B j ∧
    level K B j ≤ b*level K M j / (b + level K M j) := by
  let C := level K M j
  let L := level K B j
  have nC := nonneg_threshold K M hK hM hj
  have nL := nonneg_threshold K B hK hB hj
  have hC : 0 ≤ C := le_csInf hne nC
  have forward (t : ℝ) (ht : t ∈ levels K M j) : b*t/(b+t) ∈ levels K B j := by
    have ht0 := nC _ ht
    obtain ⟨F,hF⟩ := ht
    refine ⟨F,fun z hz => ?_⟩
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by linarith : 0 < b+t)]
    linarith only [mul_lt_mul_of_pos_left (hF z hz) hb, mul_le_mul_of_nonneg_left (hu (F z)) ht0]
  obtain ⟨t₀,ht₀⟩ := hne
  constructor
  · apply le_csInf ⟨_,forward t₀ ht₀⟩
    intro t ht
    have ht0 := nL _ ht
    rw [div_le_iff₀ (by linarith : 0 < a + level K M j)]
    change a*C ≤ t*(a+C)
    by_cases ha' : a ≤ t
    · nlinarith only [mul_le_mul_of_nonneg_right ha' hC,mul_nonneg ht0 ha.le]
    have hpos := sub_pos.mpr (lt_of_not_ge ha')
    have he : a*t/(a-t) ∈ levels K M j := by
      obtain ⟨F,hF⟩ := ht
      refine ⟨F,fun z hz => ?_⟩
      rw [div_mul_eq_mul_div,lt_div_iff₀ hpos]
      linarith only [mul_lt_mul_of_pos_left (hF z hz) ha,mul_le_mul_of_nonneg_left (hl (F z)) ht0]
    have h : C ≤ a*t/(a-t) := csInf_le ⟨0,fun _ hz => nC _ hz⟩ he
    linarith only [(le_div_iff₀ hpos).mp h]
  · have aux (t : ℝ) (ht : t ∈ levels K M j) : L*(b+t) ≤ b*t := by
      have ht0 := nC _ ht
      exact (le_div_iff₀ (by linarith : 0 < b+t)).mp
        (csInf_le ⟨0,fun _ hz => nL _ hz⟩ (forward t ht))
    have hpos : 0 < b-L := by
      have hi := aux t₀ ht₀
      by_contra! h
      have he : b ≤ L := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right he (add_pos_of_pos_of_nonneg hb (nC _ ht₀)).le,
        hi,mul_pos hb hb]
    have h : L*b/(b-L) ≤ C := by
      apply le_csInf ⟨_,ht₀⟩
      intro t ht
      rw [div_le_iff₀ hpos]
      linarith only [aux _ ht]
    change L ≤ b*C/(b+C)
    rw [le_div_iff₀ (by linarith : 0 < b+C)]
    linarith only [(div_le_iff₀ hpos).mp h]
end Intval2Lean.Structured
