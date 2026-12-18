import Intval2Lean.Audit
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace Intval2Lean.Polarization

/-- Values of the three linear forms on a single direction. -/
structure Values where
  a : ℝ
  b : ℝ
  c : ℝ

def sym (x y z : Values) : ℝ :=
  x.a*y.b*z.c + x.a*y.c*z.b + x.b*y.a*z.c +
  x.b*y.c*z.a + x.c*y.a*z.b + x.c*y.b*z.a

def sign (u : Bool) : ℝ := if u then 1 else -1

def combine (x : Values) (e : Bool × Bool) : ℝ :=
  x.a + sign e.1 * x.b + sign e.2 * x.c

noncomputable def weighted (z : Values) (e : Bool × Bool) : ℝ :=
  sign e.1 * sign e.2 * combine z e / 4

/-- Four terms suffice for a product gate in the mixed derivative calculation. -/
theorem four (x y z : Values) :
    sym x y z = ∑ e, combine x e * combine y e * weighted z e := by
  simp [Fintype.sum_prod_type, combine, weighted, sign, sym]
  ring

/-- This proves the tensor factorization after substitution of the three
direction families. The existence of the smooth approximation is separate. -/
theorem factor {q : ℕ} {I J K : Type}
    (x : Fin q → I → Values) (y : Fin q → J → Values) (z : Fin q → K → Values) :
    ∃ (a : (Fin q × Bool × Bool) → I → ℝ)
      (b : (Fin q × Bool × Bool) → J → ℝ)
      (c : (Fin q × Bool × Bool) → K → ℝ),
    ∀ i j k, (∑ t, sym (x t i) (y t j) (z t k)) = ∑ r, a r i * b r j * c r k := by
  refine ⟨fun r i => combine (x r.1 i) r.2, fun r j => combine (y r.1 j) r.2,
    fun r k => weighted (z r.1 k) r.2, ?_⟩
  intro i j k
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun t _ => four (x t i) (y t j) (z t k)

#intval2lean_check four
#intval2lean_check factor
#print axioms factor
end Intval2Lean.Polarization
