import Intval2Lean.Structured.Error

set_option autoImplicit false
namespace Intval2Lean.Structured.Trajectory

/-- A rational contraction, a local error allowance and a proposed running bound. -/
structure Step where
  factor : ℚ
  allowance : ℚ
  cap : ℚ

/-- The application must justify the local error inequality at every time step. -/
def Follows (initial : ℝ) (steps : List Step) (final : ℝ) : Prop :=
  match steps with
  | [] => final = initial
  | s :: rest => ∃ next : ℝ,
      next ≤ (s.factor : ℝ) * initial + s.allowance ∧ Follows next rest final

def check (start : ℚ) (steps : List Step) (bound : ℚ) : Bool :=
  match steps with
  | [] => decide (start ≤ bound)
  | s :: rest =>
    decide (0 ≤ s.factor ∧ s.factor ≤ 1 ∧ 0 ≤ s.allowance ∧
      s.factor * start + s.allowance ≤ s.cap) && check s.cap rest bound

/-- Each rational cap may round upwards. The final result holds for all real
trajectories satisfying the local hypotheses, including variable time steps. -/
theorem check_sound {start bound : ℚ} {steps : List Step} {initial final : ℝ}
    (ok : check start steps bound = true) (h₀ : initial ≤ (start : ℝ))
    (h : Follows initial steps final) : final ≤ (bound : ℝ) := by
  induction steps generalizing start initial with
  | nil =>
    simp only [check, decide_eq_true_eq] at ok
    simp only [Follows] at h
    exact h.le.trans (h₀.trans (by exact_mod_cast ok))
  | cons s rest ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hn,_,_,hcap⟩,tail⟩ := ok
    simp only [Follows] at h
    obtain ⟨next,step,restOK⟩ := h
    apply ih tail _ restOK
    have hp : 0 ≤ (s.factor : ℝ) := by exact_mod_cast hn
    exact step.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h₀ hp) _).trans
      (by exact_mod_cast hcap))

end Intval2Lean.Structured.Trajectory
