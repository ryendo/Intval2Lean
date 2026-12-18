import Intval2Lean.Structured.Lumped

set_option autoImplicit false
namespace Intval2Lean.Structured

/-- The second enclosure must be provided for the intended reference level. -/
theorem level_gap {d r dl du rl ru : ℝ} (hd : dl ≤ d ∧ d ≤ du)
    (hr : rl ≤ r ∧ r ≤ ru) : dl - ru ≤ d - r ∧ d - r ≤ du - rl :=
  ⟨sub_le_sub hd.1 hr.2, sub_le_sub hd.2 hr.1⟩

/-- Opposite signs of the errors for two levels, or a sign reversal under
refinement when the two reference levels coincide. -/
theorem straddle {d e r s a b c h : ℝ}
    (hd : d ≤ a) (hr : b ≤ r) (hs : s ≤ c) (he : h ≤ e)
    (hl : a < b) (hu : c < h) : d < r ∧ s < e :=
  ⟨hd.trans_lt (hl.trans_le hr), hs.trans_lt (hu.trans_le he)⟩

end Intval2Lean.Structured
