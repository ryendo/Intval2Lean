/- Copyright 2026 Cavallina formalization contributors. Apache-2.0.
Adapted for the Intval2Lean namespace and pinned Lean toolchain. -/
import Intval2Lean.Structured.Shared

set_option autoImplicit false
namespace Intval2Lean.Structured.Error
open Finset
noncomputable section

/-- Dual norm on a Dirichlet chain. Here g is any admissible flux,
d a vector of edge differences, c the edge conductances. -/
theorem flux {n : ℕ} (g d c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    (∑ i, g i*d i)^2 ≤ (∑ i, g i ^2/c i)*(∑ i, c i*d i^2) := by
  let s := ∑ i, g i*d i
  let t := ∑ i, c i*d i^2
  have aux (z : ℝ) : 0 ≤ (∑ i, g i^2/c i) - 2*z*s + z^2*t := by
    unfold s t
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply sum_nonneg
    intro i _
    have hd := (div_mul_cancel₀ (g i^2) (hc i).ne')
    apply nonneg_of_mul_nonneg_left _ (hc i)
    linarith only [hd,sq_nonneg (g i - z*c i*d i)]
  have ht : 0 ≤ t := sum_nonneg fun i _ => mul_nonneg (hc i).le (sq_nonneg _)
  rcases ht.eq_or_lt with ht'|ht'
  · have hd (i) : d i = 0 := by
      have h : c i*d i^2 ≤ t := single_le_sum
        (f:=fun j => c j*d j^2) (fun j _ => mul_nonneg (hc j).le (sq_nonneg _)) (mem_univ i)
      by_contra he
      exact (not_lt_of_ge (h.trans ht'.ge)) (mul_pos (hc i) (sq_pos_of_ne_zero he))
    simp [hd]
  · have hu := aux (s/t)
    have h1 := div_mul_cancel₀ s ht'.ne'
    change s^2 ≤ _*t
    linarith only [mul_nonneg hu ht,congrArg (fun z => s*z) h1,congrArg (fun z => z^2) h1]

/-- Weighted centering chooses the best constant added to every flux. -/
theorem centering {n : ℕ} (p w : Fin n → ℝ) (m t : ℝ)
    (hm : ∑ i, w i * (p i-m) = 0) :
    ∑ i, w i * (p i-t)^2 = ∑ i, w i * (p i-m)^2 + (m-t)^2 * ∑ i, w i := by
  have he (i) : w i*(p i-t)^2 =
      w i*(p i-m)^2 + (m-t)^2*w i + 2*(m-t)*(w i*(p i-m)) := by ring
  simp only [he,sum_add_distrib,← mul_sum,hm,mul_zero,add_zero]

theorem simultaneous (x y a b t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : t^2 ≤ a*x) (hy : t^2 ≤ b*y) :
    t^2 ≤ a*b/(a+b)*(x+y) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (add_pos ha hb)]
  linarith only [mul_le_mul_of_nonneg_left hx hb.le,mul_le_mul_of_nonneg_left hy ha.le]

/-- Correction followed by an independent residual cap. The scalar r
is the residual on the error after correction; energy equals that pairing. -/
theorem correction_bound (E C E' U : ℝ) (he : E=C+E') (hp : 0 ≤ E')
    (hu : 0 ≤ U) (h : E'^2 ≤ U*E') : C ≤ E ∧ E ≤ C+U := by
  have hl : E' ≤ U := by
    by_contra! h'
    nlinarith only [mul_pos (hu.trans_lt h') (sub_pos.mpr h'),h]
  constructor <;> linarith

/-- A posteriori step for a fixed discrete space, with an arbitrary time step. -/
theorem time_step (d old step err u : ℝ) (hd : 0 < d)
    (he : err ≤ step+u) (hb : d*step ≤ old) :
    err ≤ old/d+u := by
  exact he.trans (add_le_add_left (by rw [le_div_iff₀ hd]; linarith) _)

/-- Uniform correction bound for all orientations. y denotes the squared
central energy norm of the error, z its energy under the actual operator. -/
theorem universal (d u v y z : ℝ) (hd : d < 1) (hp : 0 ≤ z)
    (h : (1-d)*y ≤ z) (hr : z^2 ≤ (u+v)^2*y) :
    z ≤ (u+v)^2/(1-d) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-d)]
  by_contra! hh
  have hz := (sq_nonneg (u+v)).trans_lt hh
  have hz' : 0 < z := by
    rcases hp.eq_or_lt with e|p
    · rw [← e,zero_mul] at hz
      exact (lt_irrefl _ hz).elim
    · exact p
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (u+v)),
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hd.le),
    mul_lt_mul_of_pos_right hh hz']
end
end Intval2Lean.Structured.Error
