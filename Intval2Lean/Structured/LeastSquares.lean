import Intval2Lean.Structured.Graph
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
namespace Intval2Lean.Structured.Graph
open Finset

/-- Oriented observation of the potential at src minus the potential at dst. -/
structure Edge (n : ℕ) where
  src : Fin n
  dst : Fin n
  weight : ℚ
  obs : ℚ

variable {n m : ℕ} (E : Fin m → Edge n)

def price (x : Fin n → ℚ) : ℚ :=
  ∑ i, (E i).weight * (x (E i).src - x (E i).dst - (E i).obs)^2

noncomputable def loss (x : Fin n → ℝ) : ℝ :=
  ∑ i, ((E i).weight : ℝ) * (x (E i).src - x (E i).dst - (E i).obs)^2

def dual (f : Fin m → ℚ) : ℚ :=
  ∑ i, (-2 * f i * (E i).obs - (f i)^2 / (E i).weight)

def balanced (f : Fin m → ℚ) (v : Fin n) : Prop :=
  (∑ i, if (E i).src = v then f i else 0) =
  (∑ i, if (E i).dst = v then f i else 0)

instance (f : Fin m → ℚ) (v : Fin n) : Decidable (balanced E f v) := by
  unfold balanced
  infer_instance

theorem cancel_flow (f : Fin m → ℚ) (h : ∀ v, balanced E f v) (y : Fin n → ℝ) :
    ∑ i, (f i : ℝ) * (y (E i).src - y (E i).dst) = 0 := by
  have group (g : Fin m → Fin n) :
      ∑ i, (f i : ℝ) * y (g i) =
        ∑ v, (↑(∑ i, if g i = v then f i else 0) : ℝ) * y v := by
    simp only [Rat.cast_sum, sum_mul]
    rw [sum_comm (s := univ) (t := univ)]
    simp [ite_mul, apply_ite Rat.cast]
  simp only [mul_sub, sum_sub_distrib]
  rw [group (fun i => (E i).src), group (fun i => (E i).dst)]
  exact sub_eq_zero.mpr (sum_congr rfl fun v _ => by rw [show _ = _ from h v])

theorem dual_lower (f : Fin m → ℚ) (hw : ∀ i, 0 < (E i).weight)
    (h : ∀ v, balanced E f v) (y : Fin n → ℝ) : (dual E f : ℝ) ≤ loss E y := by
  have step (w a z t : ℝ) (hp : 0 < w) :
      -2*t*z - t^2/w + 2*(t*a) ≤ w*(a-z)^2 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [sq_nonneg (w*(a-z)-t), div_mul_cancel₀ (t^2) hp.ne']
  unfold dual loss
  push_cast
  rw [← add_zero (∑ i, (-2 * (f i : ℝ) * (E i).obs - (f i : ℝ)^2 / (E i).weight)),
      ← mul_zero (2 : ℝ), ← cancel_flow E f h y, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => step _ _ _ _ (by exact_mod_cast hw i)

theorem price_eq (x : Fin n → ℚ) :
    (price E x : ℝ) = loss E (fun i => x i) := by
  unfold price loss
  push_cast
  rfl

/-- Enclose the excess objective over all real potentials. The trial and the
circulation need only pass the four rational checks below. -/
theorem excess (x trial : Fin n → ℚ) (f : Fin m → ℚ) (lo hi : ℚ)
    (hw : ∀ i, 0 < (E i).weight) (h : ∀ v, balanced E f v)
    (hl : lo ≤ price E x - price E trial) (hu : price E x - dual E f ≤ hi) :
    (lo : ℝ) ≤ loss E (fun i => x i) - sInf (Set.range (loss E)) ∧
    loss E (fun i => x i) - sInf (Set.range (loss E)) ≤ (hi : ℝ) := by
  have lower : ∀ z ∈ Set.range (loss E), (dual E f : ℝ) ≤ z := by
    rintro _ ⟨y,rfl⟩
    exact dual_lower E f hw h y
  rw [← price_eq]
  constructor
  · have h₁ : sInf (Set.range (loss E)) ≤ (price E trial : ℝ) := by
      rw [price_eq]
      exact csInf_le ⟨_,lower⟩ (Set.mem_range_self _)
    exact le_trans (by exact_mod_cast hl) (sub_le_sub_left h₁ _)
  · have h₂ := le_csInf (Set.range_nonempty (loss E)) lower
    exact le_trans (sub_le_sub_left h₂ _) (by exact_mod_cast hu)

end Intval2Lean.Structured.Graph
