/- Copyright 2026 Cavallina formalization contributors. Apache-2.0.
Adapted for the Intval2Lean namespace and pinned Lean toolchain. -/
import Intval2Lean.Structured.Diagonal
import Mathlib.Tactic.Positivity

set_option autoImplicit false
namespace Intval2Lean.Structured.Shared
/- The mass uses units |Q|/24 and the stiffness is multiplied by 24/|Q|.
R,S are the two positive conductances divided by |Q|, so μ=R+S. -/
noncomputable section
def sum4 (a b c d : ℝ) := a+b+c+d
def mix (a b c d : ℝ) := a+d-b-c
def avg (a b c d : ℝ) :=
  3/2*(sum4 a b c d)^2+1/2*(mix a b c d)^2+(a-d)^2+(b-c)^2

theorem channels (a b c d : ℝ) :
    mCell a b d + mCell a d c = avg a b c d + sum4 a b c d * mix a b c d ∧
    mCell a b c + mCell d c b = avg a b c d - sum4 a b c d * mix a b c d := by
  unfold mCell avg sum4 mix
  constructor <;> ring

theorem k_channels (R S a b c d : ℝ) :
    12*(right R S a b c + right R S d c b) =
    6*(R+S)*(mix a b c d)^2 + 6*R*(a+c-b-d)^2 + 6*S*(a+b-c-d)^2 := by
  unfold mix right
  ring

theorem pencil (s k μ x y P : ℝ) (hs : 0 ≤ s) (hk : 0 ≤ k) (hm : 0 ≤ μ)
    (hp : 3*s/2*x^2 + (s/2+6*k*μ)*y^2 ≤ P) :
    (3*s+36*k*μ)*(s*x*y)^2 ≤ s*P^2 := by
  have hp0 : 0 ≤ 3*s/2*x^2 + (s/2+6*k*μ)*y^2 := by positivity
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp 2) hs
  have he := mul_nonneg hs (sq_nonneg (3*s/2*x^2 - (s/2+6*k*μ)*y^2))
  linarith only [ht, he]

theorem cross (μ K M x y : ℝ) (hμ : 0 ≤ μ) (hk : 6*μ*y^2 ≤ K)
    (hm : 3/2*x^2 ≤ M) :
    9*μ*(x*y)^2 ≤ K*M := by
  have h1 : 0 ≤ 6*μ*y^2 := by positivity
  have h2 : 0 ≤ 3/2*x^2 := by positivity
  linarith only [mul_le_mul hk hm h2 (h1.trans hk)]

/-- Transfer a lower bound on the complement of k modes to any orientation. -/
theorem move_barrier (K M E μ θ b : ℝ) (hm : 0 ≤ M) (hk : b*M ≤ K)
    (hb : 0 < b) (hp : 0 < μ) (ht : 0 < θ) (h : θ < b)
    (hd : 9*μ*E^2 ≤ K*M) (hw : θ^2*b ≤ 9*μ*(b-θ)^2) :
    θ*(M+E) ≤ K := by
  have hK := (mul_nonneg hb.le hm).trans hk
  have huv : b*(θ*E) ≤ (b-θ)*K := by
    by_contra! hh
    have hx := mul_nonneg (sub_nonneg.mpr h.le) hK
    have hsq := (sq_lt_sq₀ hx (hx.trans hh.le)).mpr hh
    have h1 := mul_le_mul_of_nonneg_left hd (show 0 ≤ b^2*θ^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hw (show 0 ≤ b*K*M by positivity)
    have h3 := mul_le_mul_of_nonneg_right hk (show 0 ≤ 9*μ*(b-θ)^2*K by positivity)
    linarith only [h1,h2,h3,mul_lt_mul_of_pos_left hsq (show 0 < 9*μ by positivity)]
  apply le_of_mul_le_mul_left _ hb
  linarith only [huv,mul_le_mul_of_nonneg_left hk ht.le]

/-- Dual cost of the two local channels, without a local matrix inverse. -/
theorem local_dual (a b x y v w : ℝ) :
    a*b*(x*w+y*v)^2 ≤ (a*x^2+b*y^2)*(a*v^2+b*w^2) := by
  linarith only [sq_nonneg (a*x*v-b*y*w)]
end
end Intval2Lean.Structured.Shared

namespace Intval2Lean.Structured.Shared
theorem lump_defect (a b c d : ℝ) :
    6*(a^2+b^2+c^2+d^2)-avg a b c d =
    (mix a b c d)^2+(a+c-b-d)^2+(a+b-c-d)^2 := by
  unfold avg mix sum4
  ring

theorem cap_defect (a b c : ℝ) :
    4*(a^2+b^2+c^2)-mCell a b c ≤ 3*((b-a)^2+(c-a)^2) := by
  unfold mCell
  linarith only [sq_nonneg (b+c-2*a)]

theorem five (P L A d q : ℝ) (hd : 0 ≤ d) (hd1 : d < 1) (hq : 0 ≤ q)
    (hL : P ≤ L) (hU : L ≤ (1+q)*P)
    (h₁ : (1-d)*P ≤ A) (h₂ : A ≤ (1+d)*P) :
    (1-d)/(1+q)*L ≤ A ∧ A ≤ (1+d)*L := by
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < 1+q)]
    linarith only [mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr hd1.le),
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+q by linarith)]
  · exact h₂.trans (mul_le_mul_of_nonneg_left hL (by linarith))
end Intval2Lean.Structured.Shared
