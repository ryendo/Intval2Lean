import Intval2Lean.PackedSeparable
import Intval2Lean.DirectedGrid

namespace Intval2Lean.ChannelBounds
open RadixProduct PackedInterval PackedSeparable

private theorem ones_product (b : ℤ) (p : ℕ) :
    (b-1)*horner b (List.replicate p 1) = b^p-1 := by
  induction p with
  | zero => simp [horner]
  | succ p ih =>
    rw [List.replicate_succ,horner,pow_succ]
    calc
      _ = b - 1 + b*((b-1)*horner b (List.replicate p 1)) := by ring
      _ = _ := by rw [ih]; ring

theorem checked_ones {b z : ℤ} (p : ℕ) (hb : 1 < b)
    (hz : (b-1)*z = b^p-1) : horner b (List.replicate p 1) = z := by
  exact mul_left_cancel₀ (by omega : b-1 ≠ 0) ((ones_product b p).trans hz.symm)

/-- Both endpoints are packed in the same radix. The lower endpoint has a
fixed bias and the second word stores its width. -/
def word {n p} {s : Config n p} (e : Bulk.Layout s s.c) (l w : ℕ)
    (hl : l < (2^(s.w+1))^p) (hw : w < (2^(s.w+1))^p) : ScoredRow p s.c s.base :=
  Bulk.scored e l w _ hl hw rfl

abbrev ChannelRows {n p} (s : Config n p) := Channel → ScoredRow p s.c s.base

def score {n p} {s : Config n p} (rs : ChannelRows s) (t : Channel) : ℤ := (rs t).scores.1

structure BoundRow {n p} (s : Config n p) where
  channels : ChannelRows s
  output : ScoredRow p s.c s.base
  lower : Compare s (4*output.scores.1) (low (score channels))
  upper : Compare s (high (score channels)) (4*output.scores.2)

def value {n p} {s : Config n p} (r : BoundRow s) (t : Channel) (j : Fin p) : ℤ :=
  ((r.channels t).atFin j).1

theorem integer_bounds {n p} {s : Config n p} (hm : 4*s.c ≤ s.M) (r : BoundRow s) (j : Fin p) :
    4*(r.output.atFin j).1 ≤ low (fun t => value r t j) ∧
    high (fun t => value r t j) ≤ 4*(r.output.atFin j).2 := by
  have hz t : score r.channels t = pack s.base (value r t) := by
    rw [score,scores_eq]; rfl
  have hl : low (score r.channels) = pack s.base (fun j => low (fun t => value r t j)) := by
    simp [low,hz,← pack_add,← pack_sub]
  have hu : high (score r.channels) = pack s.base (fun j => high (fun t => value r t j)) := by
    simp [high,hz,← pack_add]
  have vbound t j : -s.c ≤ value r t j ∧ value r t j ≤ s.c := by
    have h := (r.channels t).bounds j
    exact ⟨h.1,h.2.1.trans h.2.2⟩
  have ub j : |low (fun t => value r t j)| ≤ s.M ∧ |high (fun t => value r t j)| ≤ s.M := by
    have := vbound .mid j; have := vbound .magDiff j
    have := vbound .magSum j; have := vbound .rad j
    simp only [low, high, abs_le]; omega
  have cb j : |4*(r.output.atFin j).1| ≤ s.M ∧ |4*(r.output.atFin j).2| ≤ s.M := by
    have := r.output.bounds j
    simp only [abs_le]; omega
  constructor
  · apply compare_ok s.w s.M _ _ (fun j => (cb j).1) (fun j => (ub j).1) s.guardSize _ j
    have h := r.lower
    unfold Compare at h
    simpa only [← ones_eq s, ← hl, pack_scale,scores_eq] using h
  · apply compare_ok s.w s.M _ _ (fun j => (ub j).2) (fun j => (cb j).2) s.guardSize _ j
    have h := r.upper
    unfold Compare at h
    simpa only [← ones_eq s, ← hu, pack_scale,scores_eq] using h

/-- Restore both exact output endpoints, including all the bits removed
by directed rounding. The bounds describe the four submitted integer
matrices; the separate product identities identify them with the factors. -/
theorem original_bounds {m n p} {s : Config n p} (hm : 4*s.c ≤ s.M)
    (rows : Fin m → BoundRow s) {d : ℕ} (hd : 0 < d) (g : DirectedGrid.Gaps m p)
    (i : Fin m) (j : Fin p) :
    let c := DirectedGrid.outset (fun i j => PackedInterval.model ((rows i).output.atFin j) d) g
    (c i j).lo ≤ (low (fun t => value (rows i) t j) : ℚ)/(4*d) ∧
    (high (fun t => value (rows i) t j) : ℚ)/(4*d) ≤ (c i j).hi := by
  obtain ⟨l,h⟩ := integer_bounds hm (rows i) j
  have hp : (0 : ℚ) < d := by exact_mod_cast hd
  have hd4 : (0 : ℚ) < 4*d := by positivity
  dsimp only [DirectedGrid.outset, PackedInterval.model]
  constructor
  · apply le_trans (sub_le_self _ (g.nonneg i j 0))
    rw [div_le_div_iff₀ hp hd4]
    have e : 4*(((rows i).output.atFin j).1:ℚ) ≤ (low (fun t => value (rows i) t j):ℚ) := by exact_mod_cast l
    nlinarith [mul_le_mul_of_nonneg_right e hp.le]
  · apply le_trans _ (le_add_of_nonneg_right (g.nonneg i j 1))
    rw [div_le_div_iff₀ hd4 hp]
    have e : (high (fun t => value (rows i) t j):ℚ) ≤ 4*(((rows i).output.atFin j).2:ℚ) := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right e hp.le]
end Intval2Lean.ChannelBounds
