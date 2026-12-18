/- Copyright 2026 Cavallina formalization contributors. Apache-2.0.
Adapted for the Intval2Lean namespace and pinned Lean toolchain. -/
import Intval2Lean.Structured.Transfer

set_option autoImplicit false
namespace Intval2Lean.Structured
noncomputable section
-- Same 2x2 criterion as TriangleBounds.Comparison, kept local for independent replay.
/-- Positive semidefiniteness of a real symmetric 2 by 2 form. -/
private theorem psd₂ (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : b^2 ≤ a*c)
    (x y : ℝ) : 0 ≤ a*x^2 + 2*b*x*y + c*y^2 := by
  rcases ha.eq_or_lt with he | hp
  · have hb : b = 0 := by nlinarith [sq_nonneg b]
    simpa [← he, hb] using mul_nonneg hc (sq_nonneg y)
  apply nonneg_of_mul_nonneg_right _ hp
  nlinarith only [sq_nonneg (a*x+b*y), mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg y)]


def form (u v w p q : ℝ) := u*p^2+v*q^2+w*(p-q)^2

theorem stencil (a b d p q : ℝ) :
    (b*p)^2+(d*q-a*p)^2 = form (a^2+b^2-a*d) (d*(d-a)) (a*d) p q := by
  unfold form
  ring

theorem form_nonneg (u v w p q : ℝ) (hu : 0 ≤ u+w) (hv : 0 ≤ v+w)
    (hh : 0 ≤ u*v+v*w+w*u) : 0 ≤ form u v w p q := by
  have h := psd₂ (u+w) (-w) (v+w) hu hv (by nlinarith only [hh]) p q
  unfold form
  linarith only [h]

theorem precondition (a b lo hi p q : ℝ) (h₁ : lo ≤ a^2+b^2) (h₂ : lo ≤ 1)
    (h₃ : a^2+b^2 ≤ hi) (h₄ : 1 ≤ hi)
    (hl : 0 ≤ lo^2-(1+a^2+b^2)*lo+b^2)
    (hu : 0 ≤ hi^2-(1+a^2+b^2)*hi+b^2) :
    lo*(p^2+q^2) ≤ (b*p)^2+(q-a*p)^2 ∧ (b*p)^2+(q-a*p)^2 ≤ hi*(p^2+q^2) := by
  constructor
  · have h := psd₂ (a^2+b^2-lo) (-a) (1-lo) (by linarith) (by linarith)
      (by nlinarith only [hl]) p q
    linarith only [h]
  · have h := psd₂ (hi-(a^2+b^2)) a (hi-1) (by linarith) (by linarith)
      (by nlinarith only [hu]) p q
    linarith only [h]

def red (F : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :=
  let u := (x+y)/2
  let v := (x+z)/2
  let w := (y+z)/2
  F x u v + F u y w + F v w z + F w v u
def eCell (a b d x y z : ℝ) := (b*(y-x))^2+(d*(z-x)-a*(y-x))^2
def mCell (x y z : ℝ) := x^2+y^2+z^2+(x+y+z)^2
def lCell (x y z : ℝ) := 4*(x^2+y^2+z^2)

theorem refine_cell (a b d x y z : ℝ) :
    red (eCell a b d) x y z = eCell a b d x y z ∧
    red mCell x y z = 4*mCell x y z ∧
    red lCell x y z = 3*mCell x y z + lCell x y z := by
  unfold red eCell mCell lCell
  constructor
  · ring
  constructor <;> ring

def elementary (u v w : ℝ) := u*v+v*w+w*u
theorem physical (a b : ℝ) :
    elementary (a^2+b^2-a) (1-a) a = b^2 ∧
    (a^2+b^2-a)+(1-a) = (1-a)^2+b^2 := by
  unfold elementary
  constructor <;> ring

def char4 (s r p t : ℝ) :=
  6*s^3 + 4*s*r - 2*p - (70*s^2 + 14*r)*t + 220*s*t^2 - 200*t^3

theorem cubic (u v w t : ℝ) :
    let d := 2*(u+v+w)-6*t
    d^3-d*((u+t)^2+(v+t)^2+(w+t)^2)-2*(u+t)*(v+t)*(w+t) =
    char4 (u+v+w) (elementary u v w) (u*v*w) t := by
  unfold char4 elementary
  ring

theorem recover4 (s r p S R P : ℝ) (h : ∀ t, char4 s r p t = char4 S R P t) :
    s = S ∧ r = R ∧ p = P := by
  have e := h 0
  have f := h 1
  have g := h (-1)
  unfold char4 at e f g
  have hs : s = S := by linarith only [e,f,g]
  subst S
  have hr : r = R := by linarith only [e,f,g]
  subst R
  exact ⟨rfl,rfl,by linarith only [e]⟩
end
end Intval2Lean.Structured
