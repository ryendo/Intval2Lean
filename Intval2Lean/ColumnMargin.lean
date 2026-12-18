import Intval2Lean.ColumnCover

namespace Intval2Lean.ColumnCover

/-- A weighted residual budget. The same row sums work for all columns
if the entrywise errors factor into an inner weight and a column scale. -/
theorem margin {m n p r} (f : Plan p r) (X : Reals m n) (Y : Reals n p) (V : Reals n r)
    {T : Boxes m r} {C : Boxes m p} (h : Encloses T (X*V))
    (d : Fin n → ℝ) (e : Fin p → ℝ) (R : Fin m → ℝ)
    (he : ∀ j, 0 ≤ e j)
    (err : ∀ k j, |Y k j - V k (f.column j) * (↑(f.weight j) + 1)| ≤ d k * e j)
    (row : ∀ i, ∑ k, |X i k| * d k ≤ R i)
    (slack : ∀ i j, ((C i j).lo : ℝ) + R i * e j ≤ ((expand f T i j).lo : ℝ) ∧
      ((expand f T i j).hi : ℝ) + R i * e j ≤ ((C i j).hi : ℝ)) :
    Encloses C (X*Y) := by
  intro i j
  let s : ℝ := ↑(f.weight j) + 1
  have hs : 0 ≤ s := by unfold s; positivity
  have hd : |(X*Y) i j - (X*V) i (f.column j) * s| ≤ R i * e j := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (row i) (he j))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    rw [mul_assoc, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (err k j) (abs_nonneg _)
  obtain ⟨hl,hu⟩ := h i (f.column j)
  obtain ⟨sl,su⟩ := slack i j
  simp only [expand, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at sl su
  obtain ⟨dl,du⟩ := abs_le.mp hd
  constructor
  · have h₁ := sl.trans (mul_le_mul_of_nonneg_right hl hs)
    linarith
  · have h₂ := (add_le_add_left (mul_le_mul_of_nonneg_right hu hs) (R i * e j)).trans su
    linarith

end Intval2Lean.ColumnCover
