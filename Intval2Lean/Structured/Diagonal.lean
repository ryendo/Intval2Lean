/- Copyright 2026 Cavallina formalization contributors. Apache-2.0.
Adapted for the Intval2Lean namespace and pinned Lean toolchain. -/
import Intval2Lean.Structured.Structure

set_option autoImplicit false
namespace Intval2Lean.Structured
noncomputable section

/-- Twice the energy of one right triangle. The common rectangle has
horizontal and vertical weights R=height/width, S=width/height. -/
def right (R S a b c : ℝ) := R*(b-a)^2+S*(c-a)^2

theorem diagonal (R S a b c d : ℝ) :
    right R S a b c + right R S d c b = right R S b a d + right R S c d a ∧
    mCell a b d + mCell a d c - (mCell a b c + mCell d c b) =
      2*((a+d)^2-(b+c)^2) := by
  unfold right mCell
  constructor <;> ring

/-- On a rectangle, choose either diagonal.
Carry out the change of mass at fixed vertex values. -/
theorem choose_diagonal (a b c d : ℝ) :
    mCell a b c + mCell d c b ≤ mCell a b d + mCell a d c ↔
    (b+c)^2 ≤ (a+d)^2 := by
  have e := (diagonal 1 1 a b c d).2
  constructor <;> intro h <;> linarith

def kRight (X Y : ℝ) := (2:ℝ)/15*(X+Y) - X*Y/(20*(X+Y))

/-- Shape coefficient after multiplying the interpolation formula by
60*(X+Y), with X,Y the squared leg lengths. -/
theorem kRight_eq (X Y : ℝ) (h : 0 < X+Y) :
    60*(X+Y)*kRight X Y = 8*(X+Y)^2 - 3*X*Y := by
  have aux : 20*(X+Y)*(X*Y/(20*(X+Y))) = X*Y :=
    mul_div_cancel₀ _ (by linarith : 20*(X+Y) ≠ 0)
  unfold kRight
  linarith only [aux]

theorem kRight_mono (X Y Z : ℝ) (hx : 0 < X) (hy : 0 < Y) (hz : X ≤ Z) :
    kRight X Y ≤ kRight Z Y := by
  have hp : 0 < X+Y := by linarith
  have hq : 0 < Z+Y := by linarith
  have e₁ := congrArg (fun r => (Z+Y)*r) (kRight_eq X Y hp)
  have e₂ := congrArg (fun r => (X+Y)*r) (kRight_eq Z Y hq)
  have hpq : 0 < 60*(X+Y)*(Z+Y) := mul_pos (mul_pos (by norm_num) hp) hq
  apply le_of_mul_le_mul_left _ hpq
  have h : 0 ≤ 8*(X+Y)*(Z+Y)-3*Y^2 := by
    have hz0 := hx.trans_le hz
    nlinarith only [mul_pos hx hz0, mul_pos hx hy, mul_pos hz0 hy, sq_nonneg Y]
  linarith only [e₁,e₂,mul_nonneg (sub_nonneg.mpr hz) h]

/-- At a fixed vector the more favorable diagonal cannot raise the quotient. -/
theorem improved (E M D : ℝ) (he : 0 ≤ E) (hm : 0 < M) (hd : 0 ≤ D) :
    E/(M+D) ≤ E/M := by
  rw [div_le_div_iff₀ (by linarith : 0 < M+D) hm]
  linarith only [mul_nonneg he hd]

/-- On the subspace selected by the index argument, use the projection
estimate and energy splitting. C is an upper bound on the norm constant. -/
theorem projection_lower (t C x y e r F : ℝ) (ht : 0 < t) (hx : 0 ≤ x)
    (ha : x ≤ y+C*r) (hi : t*y^2 ≤ e) (hs : e+r^2 ≤ F) :
    t/(1+C^2*t)*x^2 ≤ F := by
  have hu : x^2 ≤ (y+C*r)^2 := by nlinarith only [ha,hx]
  have hb : 0 < 1+C^2*t := by linarith [mul_nonneg (sq_nonneg C) ht.le]
  rw [div_mul_eq_mul_div,div_le_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_left hu ht.le,
    mul_le_mul_of_nonneg_left (add_le_add_left hi (r^2)) hb.le,
    mul_le_mul_of_nonneg_left hs hb.le,sq_nonneg (r-t*C*y)]

end
end Intval2Lean.Structured

namespace Intval2Lean.Structured
/-- Exact decrement after adding an independent residual correction.
E is the bubble energy, V its mass, l the old Rayleigh quotient. -/
theorem correction (l E V R : ℝ) (he : 0 < E) (hl : 0 ≤ l) (hv : 0 ≤ V) :
    -2*R*(R/E)+(E-l*V)*(R/E)^2 ≤ -(R^2/E) := by
  have h : E*(R/E)=R := mul_div_cancel₀ _ he.ne'
  have d : R*(R/E) = R^2/E := by rw [← mul_div_assoc,sq]
  linarith only [congrArg (fun z => z*(R/E)) h,d,mul_nonneg (mul_nonneg hl hv) (sq_nonneg (R/E))]

/-- Integral of a coarse linear function times the diagonal midpoint hat.
Each of the six fine triangles contributes its area divided by 12. -/
theorem midpoint_mass (a b c d : ℝ) :
    let z := (a+d)/2
    (2*z+a+(a+b)/2)+(2*z+d+(b+d)/2)+(2*z+(a+b)/2+(b+d)/2) +
    (2*z+a+(a+c)/2)+(2*z+d+(c+d)/2)+(2*z+(a+c)/2+(c+d)/2) =
    2*(5*(a+d)+b+c) := by ring

theorem midpoint_energy (a b c d R S : ℝ) :
    2*(R+S)*((a+d)/2)-R*((a+c)/2+(b+d)/2)-S*((a+b)/2+(c+d)/2) =
    (R+S)/2*(a+d-b-c) := by ring
end Intval2Lean.Structured
