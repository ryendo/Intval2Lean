import Intval2Lean.DirectedGrid
import Mathlib.Algebra.BigOperators.Field

namespace Intval2Lean.ColumnCover

/-- Each full column chooses one prototype and a positive integer multiplier.
A zero stored weight means multiplication by one. -/
structure Plan (p r : ℕ) where
  column : Fin p → Fin r
  weight : Fin p → ℕ

def cyclic (p r : ℕ) (hr : 0 < r) (weights : Array ℕ) : Plan p r :=
  ⟨fun j => ⟨j.val % r, Nat.mod_lt _ hr⟩, fun j => weights[j.val]?.getD 0⟩

def expand {m p r} (f : Plan p r) (b : Boxes m r) : Boxes m p := fun i j =>
  let s : ℚ := ↑(f.weight j) + 1
  ⟨(b i (f.column j)).lo * s, (b i (f.column j)).hi * s⟩

theorem valid {m p r} (f : Plan p r) {b : Boxes m r} (hb : Valid b) :
    Valid (expand f b) :=
  fun i j => mul_le_mul_of_nonneg_right (hb i (f.column j)) (by positivity)

/-- Different full columns may choose completely different values within
the same prototype. For each target column we instantiate the thin theorem
afresh, filling its unused columns with their lower endpoints. -/
theorem lift {m n p r} (f : Plan p r) {a : Boxes m n} {b : Boxes n r} {c : Boxes m r}
    (hb : Valid b)
    (h : ∀ X : Family a, ∀ Z : Family b, Encloses c (X.val * Z.val))
    (X : Family a) (Y : Family (expand f b)) :
    Encloses (expand f c) (X.val * Y.val) := by
  intro i j
  let s : ℝ := ↑(f.weight j) + 1
  have hs : 0 < s := by unfold s; positivity
  let Z : Reals n r := fun k t =>
    if t = f.column j then Y.val k j / s else ((b k t).lo : ℝ)
  have hz : Encloses b Z := by
    intro k t
    by_cases ht : t = f.column j
    · subst t
      have hy := Y.property k j
      simp only [expand, Box.Holds, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
        Rat.cast_one] at hy
      simp only [Z, if_true, Box.Holds, le_div_iff₀ hs, div_le_iff₀ hs]
      exact hy
    · simp only [Z, if_neg ht, Box.Holds]
      exact ⟨le_rfl, by exact_mod_cast hb k t⟩
  have hi : (c i (f.column j)).Holds ((X.val * Z) i (f.column j)) :=
    h X ⟨Z,hz⟩ i (f.column j)
  have dot : (X.val * Z) i (f.column j) = (X.val * Y.val) i j / s := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_div]
    simp only [Z, if_true, mul_div_assoc]
  rw [dot] at hi
  simp only [expand, Box.Holds, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  exact ⟨(le_div_iff₀ hs).mp hi.1, (div_le_iff₀ hs).mp hi.2⟩

/-- The two dense correction tables encode the actual submitted endpoints. -/
theorem enclosed {m n p r} (f : Plan p r) {a : Boxes m n} {b : Boxes n r} {c : Boxes m r}
    {gb : DirectedGrid.Gaps n p} (gc : DirectedGrid.Gaps m p) (hb : Valid b)
    (h : ∀ X : Family a, ∀ Z : Family b, Encloses c (X.val * Z.val))
    (X : Family a) (Y : Family (DirectedGrid.inset (expand f b) gb)) :
    Encloses (DirectedGrid.outset (expand f c) gc) (X.val * Y.val) :=
  DirectedGrid.extend gc (lift f hb h X ⟨Y.val,DirectedGrid.promote (valid f hb) Y.property⟩)



/-- One ASCII character per cell for two offsets in [0,3].
All characters decode to nonnegative coordinates even for an ill-formed producer. -/
def pairs {m n : ℕ} (data : String) (den : ℕ) : DirectedGrid.Gaps m n :=
  ⟨fun i j side =>
    let v := (String.Pos.Raw.get data ⟨i.val*n+j.val⟩).toNat - 97
    (if side = 0 then v / 4 else v % 4, den)⟩

end Intval2Lean.ColumnCover
