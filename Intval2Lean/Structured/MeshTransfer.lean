/- Copyright 2026 Cavallina formalization contributors. Apache-2.0.
Adapted for the Intval2Lean namespace and pinned Lean toolchain. -/
import Intval2Lean.Structured.Structure

set_option autoImplicit false
namespace Intval2Lean.Structured
noncomputable section
def Conditions (u v w : ℝ) := 0 ≤ u+w ∧ 0 ≤ v+w ∧ 0 ≤ elementary u v w
def lowerTest (m : Mesh) (t : ℝ) := let a : ℝ := m.A; let b : ℝ := m.B; let d : ℝ := m.D
  let c := 12*(m.n:ℝ)^2
  Conditions (c*(a^2+b^2-a*d)-t*b^2) (c*(d*(d-a))-t*b^2) (c*(a*d)-t*b^2)
def upperTest (m : Mesh) (t : ℝ) := let a : ℝ := m.A; let b : ℝ := m.B; let d : ℝ := m.D
  let c := 12*(m.n:ℝ)^2
  Conditions (t*b^2-c*(a^2+b^2-a*d)) (t*b^2-c*(d*(d-a))) (t*b^2-c*(a*d))

private theorem local_test (m : Mesh) (l h : ℝ) (hl : lowerTest m l) (hh : upperTest m h)
    (x y z : ℝ) :
    let w := (m.B:ℝ)^2 * (lCell x y z - mCell x y z)
    let v := 12*(m.n:ℝ)^2 * eCell m.A m.B m.D x y z
    l*w ≤ v ∧ v ≤ h*w := by
  have lower := form_nonneg _ _ _ (y-x) (z-x) hl.1 hl.2.1 hl.2.2
  have upper := form_nonneg _ _ _ (y-x) (z-x) hh.1 hh.2.1 hh.2.2
  unfold form at lower upper
  unfold eCell lCell mCell
  constructor
  · linarith only [lower]
  · linarith only [upper]

set_option maxHeartbeats 800000 in
theorem assembled (m : Mesh) (l h : ℝ) (hl : lowerTest m l) (hh : upperTest m h)
    (x : Vec m.dim) :
    l*(lumpMass m x-mass m x) ≤ energy m x ∧ energy m x ≤ h*(lumpMass m x-mass m x) := by
  unfold energy mass lumpMass stiffRows massRows lumpRows squares
  induction cells m.n with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons]
    simp only [Row.evalR,Int.cast_one,Int.cast_ofNat,Int.cast_zero,Int.cast_neg,Int.cast_sub,
      zero_mul,one_mul,zero_add,add_zero] at ih ⊢
    have hf := local_test m l h hl hh (getR x a.o) (getR x a.p) (getR x a.q)
    unfold eCell lCell mCell at hf
    constructor
    · linarith only [ih.1,hf.1]
    · linarith only [ih.2,hf.2]

theorem lumped_bounds (m : Mesh) (j : ℕ) (hj : 0 < j)
    (hne : (levels (energy m) (mass m) j).Nonempty) (l h : ℝ)
    (hl : 0 < l) (hh : 0 < h) (h₁ : lowerTest m l) (h₂ : upperTest m h) :
    l*eig m j/(l+eig m j) ≤ lumpEig m j ∧ lumpEig m j ≤ h*eig m j/(h+eig m j) :=
  transfer (energy m) (mass m) (lumpMass m) hj hne
    (fun x => mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (squares_nn _ x))
    (fun x => mul_nonneg (sq_nonneg _) (squares_nn _ x))
    (fun x => mul_nonneg (sq_nonneg _) (squares_nn _ x)) l h hl hh
    (fun x => (assembled m l h h₁ h₂ x).1) (fun x => (assembled m l h h₁ h₂ x).2)
end
end Intval2Lean.Structured
