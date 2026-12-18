import Intval2Lean.Alphabet

namespace Intval2Lean.ColumnDelta

open Alphabet

variable {m n p : ℕ} {A : Boxes m n} {B : Boxes n p} {C : Boxes m p}

/-- A forest on the output columns. A fixed point is a root. A child
lists the inner indices where its right column may differ from its parent. -/
structure Plan (n p : ℕ) where
  parent : Fin p → Fin p
  level : Fin p → ℕ
  edits : Fin p → Finset (Fin n)

abbrev Covers (f : Plan n p) (B : Boxes n p) :=
  ∀ j, f.parent j = j ∨
    (f.level (f.parent j) < f.level j ∧ ∀ k, k ∈ f.edits j ∨ B k j = B k (f.parent j))

/-- Check one endpoint at every root and only its increments along edges. -/
abbrev Steps (f : Plan n p) (side : Box → ℚ) (A : Boxes m n) (B : Boxes n p)
    (T : Rats m p) :=
  ∀ i j, if f.parent j = j then
    T i j = ∑ k, side (hull (A i k) (B k j))
  else
    T i j - T i (f.parent j) = ∑ k ∈ f.edits j,
      (side (hull (A i k) (B k j)) - side (hull (A i k) (B k (f.parent j))))

theorem steps_iff {f : Plan n p} (hf : Covers f B) (side : Box → ℚ) (T : Rats m p) :
    Steps f side A B T ↔ ∀ i j, T i j = ∑ k, side (hull (A i k) (B k j)) := by
  let val := fun i j k => side (hull (A i k) (B k j))
  have delta (i j) (hne : f.parent j ≠ j) :
      ∑ k ∈ f.edits j, (val i j k - val i (f.parent j) k) =
        ∑ k, val i j k - ∑ k, val i (f.parent j) k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [val, (((hf j).resolve_left hne).2 k).resolve_left hk, sub_self]
  constructor
  · intro h i j
    induction j using WellFounded.induction (measure f.level).wf with
    | h j ih =>
      have eq := h i j
      split at eq
      · exact eq
      · rename_i hne
        have prev := ih (f.parent j) ((hf j).resolve_left hne).1
        rw [prev] at eq
        exact sub_left_inj.mp (eq.trans (delta i j hne))
  · intro h i j
    split
    · exact h i j
    · rename_i hne
      rw [h, h]
      exact (delta i j hne).symm

/-- A complete test, including when every output interval is sharp. -/
theorem certificate_iff (ha : Valid A) (hb : Valid B) {f : Plan n p} (hf : Covers f B) :
    (∀ X : Family A, ∀ Y : Family B, Encloses C (X.val * Y.val)) ↔
    ∃ L U : Rats m p, Steps f Box.lo A B L ∧ Steps f Box.hi A B U ∧
      ∀ i j, (C i j).lo ≤ L i j ∧ U i j ≤ (C i j).hi := by
  rw [exact_iff ha hb]
  simp only [steps_iff hf]
  constructor
  · intro h
    exact ⟨fun i j => ∑ k, (hull (A i k) (B k j)).lo,
      fun i j => ∑ k, (hull (A i k) (B k j)).hi, fun _ _ => rfl, fun _ _ => rfl, h⟩
  · rintro ⟨L,U,hl,hu,h⟩ i j
    rw [← hl, ← hu]
    exact h i j

end Intval2Lean.ColumnDelta
