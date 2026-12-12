import Intval2Lean.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Intval2Lean.SparseCorrection

def flipBox (a : Box) : Box := ⟨-a.hi, -a.lo⟩

def fourUpper (a b : Box) : ℚ :=
  ((a.lo + a.hi) * (b.lo + b.hi) +
   (|a.hi| - |a.lo|) * (|b.hi| - |b.lo|) +
   (|a.lo| + |a.hi|) * (b.hi - b.lo) +
   (a.hi - a.lo) * (|b.lo| + |b.hi|)) / 4

def pos (x : ℚ) := max x 0

/-- Nonzero only if both intervals have endpoints of opposite signs. -/
def saving (a b : Box) : ℚ :=
  min (pos a.hi * pos b.hi) (pos (-a.lo) * pos (-b.lo))

private theorem nn (x : ℚ) : 0 ≤ pos x := le_max_right ..
private theorem monoMul {x y a b : ℚ} (hx : x ≤ a) (hy : y ≤ b) :
    pos x * pos y ≤ pos a * pos b :=
  mul_le_mul (max_le_max_right 0 hx) (max_le_max_right 0 hy) (nn _) (nn _)

theorem saving_nonneg (a b : Box) : 0 ≤ saving a b :=
  le_min (mul_nonneg (nn _) (nn _)) (mul_nonneg (nn _) (nn _))

private theorem pos_eq (x : ℚ) : pos x = (x + |x|)/2 := by
  rcases le_total x 0 with hx | hx
  · rw [pos, max_eq_right hx, abs_of_nonpos hx]; ring
  · rw [pos, max_eq_left hx, abs_of_nonneg hx]; ring

private theorem expand (a b : Box) :
    fourUpper a b = pos a.hi * pos b.hi + pos (-a.lo) * pos (-b.lo) -
      pos a.lo * pos (-b.hi) - pos (-a.hi) * pos b.lo := by
  simp only [fourUpper, pos_eq, abs_neg]
  ring

theorem upper {a b : Box} {x y : ℚ} (hx : a.ContainsRat x) (hy : b.ContainsRat y) :
    x*y ≤ fourUpper a b - saving a b := by
  have h : pos x * pos y + pos (-x) * pos (-y) ≤
      max (pos a.hi * pos b.hi) (pos (-a.lo) * pos (-b.lo)) := by
    rcases le_total x 0 with h | h
    · have ez : pos x = 0 := max_eq_right h
      rw [ez, zero_mul, zero_add]
      exact le_max_of_le_right (monoMul (neg_le_neg hx.1) (neg_le_neg hy.1))
    · have ez : pos (-x) = 0 := max_eq_right (neg_nonpos.mpr h)
      rw [ez, zero_mul, add_zero]
      exact le_max_of_le_left (monoMul hx.2 hy.2)
  have xy : x*y = pos x * pos y + pos (-x) * pos (-y) -
      pos x * pos (-y) - pos (-x) * pos y := by
    simp only [pos_eq, abs_neg]; ring
  rw [xy,expand,saving]
  linarith only [h, monoMul hx.1 (neg_le_neg hy.2), monoMul (neg_le_neg hx.2) hy.1,
    max_add_min (pos a.hi * pos b.hi) (pos (-a.lo) * pos (-b.lo))]

def corrected (a b : Box) : Box :=
  ⟨-fourUpper (flipBox a) b + saving (flipBox a) b, fourUpper a b - saving a b⟩

theorem bounds {a b : Box} {x y : ℚ} (hx : a.ContainsRat x) (hy : b.ContainsRat y) :
    (corrected a b).ContainsRat (x*y) := by
  refine ⟨?_, upper hx hy⟩
  have h := upper (a := flipBox a) (x := -x) ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩ hy
  dsimp only [corrected]
  linarith only [h]

theorem corners (a b : Box) (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    a.MulOK b (corrected a b) :=
  ⟨bounds ⟨le_rfl,ha⟩ ⟨le_rfl,hb⟩, bounds ⟨le_rfl,ha⟩ ⟨hb,le_rfl⟩,
   bounds ⟨ha,le_rfl⟩ ⟨le_rfl,hb⟩, bounds ⟨ha,le_rfl⟩ ⟨hb,le_rfl⟩⟩

variable {m n p : ℕ}

/-- The producer may select different subsets at every position. Omitting
    indices only loses precision. Finsets prevent duplicate corrections. -/
theorem enclosed_subset (A : Boxes m n) (B : Boxes n p) (C : Boxes m p)
    (ha : Valid A) (hb : Valid B) (L U : Fin m → Fin p → Finset (Fin n))
    (hl : ∀ i j, (C i j).lo ≤ -(∑ k, fourUpper (flipBox (A i k)) (B k j)) +
      ∑ k ∈ L i j, saving (flipBox (A i k)) (B k j))
    (hu : ∀ i j, (∑ k, fourUpper (A i k) (B k j)) -
      (∑ k ∈ U i j, saving (A i k) (B k j)) ≤ (C i j).hi)
    (X : Family A) (Y : Family B) : Encloses C (X.val * Y.val) := by
  apply enclosed_mul (fun i j k => corrected (A i k) (B k j)) _ X Y
  intro i j
  refine ⟨fun k => corners _ _ (ha i k) (hb k j), ?_, ?_⟩
  · simp only [corrected, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    exact (hl i j).trans (add_le_add le_rfl
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => saving_nonneg _ _)))
  · simp only [corrected, Finset.sum_sub_distrib]
    exact le_trans (sub_le_sub le_rfl
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => saving_nonneg _ _))) (hu i j)

/-- Only pairs of strict zero crossings can contribute to either saving. -/
theorem support {a b : Box}
    (h : saving a b ≠ 0) : a.lo < 0 ∧ 0 < a.hi ∧ b.lo < 0 ∧ 0 < b.hi := by
  have hs := lt_of_le_of_ne (saving_nonneg a b) (Ne.symm h)
  have u := lt_of_lt_of_le hs (min_le_left _ _)
  have l := lt_of_lt_of_le hs (min_le_right _ _)
  constructor
  · by_contra! bad
    have z : pos (-a.lo) = 0 := max_eq_right (neg_nonpos.mpr bad)
    simp [z] at l
  constructor
  · by_contra! bad
    have z : pos a.hi = 0 := max_eq_right bad
    simp [z] at u
  constructor
  · by_contra! bad
    have z : pos (-b.lo) = 0 := max_eq_right (neg_nonpos.mpr bad)
    simp [z] at l
  · by_contra! bad
    have z : pos b.hi = 0 := max_eq_right bad
    simp [z] at u

/-- The uncorrected sum is obtained by four ordinary rational products. -/
theorem four_products (A : Boxes m n) (B : Boxes n p) (i : Fin m) (j : Fin p) :
    (∑ k, fourUpper (A i k) (B k j)) =
    ((A.map (fun a => a.lo + a.hi) * B.map (fun b => b.lo + b.hi)) i j +
     (A.map (fun a => |a.hi| - |a.lo|) * B.map (fun b => |b.hi| - |b.lo|)) i j +
     (A.map (fun a => |a.lo| + |a.hi|) * B.map (fun b => b.hi - b.lo)) i j +
     (A.map (fun a => a.hi - a.lo) * B.map (fun b => |b.lo| + |b.hi|)) i j) / 4 := by
  simp only [fourUpper, Matrix.mul_apply, Matrix.map_apply, Finset.sum_add_distrib,
    div_eq_mul_inv, ← Finset.sum_mul]

#intval2lean_check support
#intval2lean_check four_products

#intval2lean_check enclosed_subset

end Intval2Lean.SparseCorrection
