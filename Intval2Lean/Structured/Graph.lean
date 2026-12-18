/- Copyright 2026 Cavallina formalization contributors. Apache-2.0.
Adapted for the Intval2Lean namespace and pinned Lean toolchain. -/
import Intval2Lean.Structured.Error

set_option autoImplicit false
namespace Intval2Lean.Structured.Graph
open Finset
variable {n : ℕ}
/-- The dot equality follows from equal divergences of f and c times the
edge differences y. This identity makes every feasible flow an upper bound. -/
theorem dual_identity (f y c : Vec n) (hc : ∀ i, 0 < c i)
    (h : ∑ i, f i * y i = ∑ i, c i * (y i)^2) :
    ∑ i, (f i)^2/c i = (∑ i, c i*(y i)^2) + ∑ i, (f i - c i*y i)^2/c i := by
  have he (i) : (f i - c i*y i)^2/c i =
      (f i)^2/c i - 2*(f i*y i) + c i*(y i)^2 := by
    apply (div_eq_iff (hc i).ne').mpr
    linarith only [div_mul_cancel₀ ((f i)^2) (hc i).ne']
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,h]
  ring

/-- Orthogonality to each zero-divergence direction suffices for optimal
energy among the chosen flow combinations. -/
theorem minimize (f d c : Vec n) (hc : ∀ i, 0 < c i)
    (h : ∑ i, f i * d i / c i = 0) :
    ∑ i, (f i)^2/c i ≤ ∑ i, (f i + d i)^2/c i := by
  have he (i) : (f i + d i)^2/c i =
      (f i)^2/c i + 2*(f i*d i/c i) + (d i)^2/c i := by
    rw [← mul_div_assoc,← add_div,← add_div]
    ring
  simp only [he,sum_add_distrib,← mul_sum,h,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hc i).le)

theorem affine {m : ℕ} (B : Vec n →ₗ[ℝ] Vec m) (f d : Vec n) (b : Vec m)
    (h : B f = b) (hd : B d = 0) (t : ℝ) :
    B (f+t • d) = b := by simp [h,hd]
end Intval2Lean.Structured.Graph
