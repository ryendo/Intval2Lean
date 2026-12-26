import Intval2Lean.SparsePoint

/-!
Integer identities for the Ozaki-style sparse proposal. These lemmas describe
the partial sums, the exact reconstruction and the optional low-channel test.
The final product certificate checks the original claim directly. No theorem
in this module assumes a particular implementation of floating-point arithmetic.
-/

namespace Intval2Lean.SparseSplit

open RadixProduct
variable {m n p r s : ℕ}

/-- An exact fixed-point expansion with possibly different slice counts on
    the two sides. Digits can be signed and individual slices can be zero. -/
def assemble (w : ℕ) (a : Fin r → Integers m n) : Integers m n :=
  fun i k => ∑ u, (2:ℤ)^(w*u.val) * a u i k

theorem reconstruct (w : ℕ) (a : Fin r → Integers m n) (b : Fin s → Integers n p)
    (i : Fin m) (j : Fin p) :
    (assemble w a * assemble w b) i j =
      ∑ u, ∑ v, (2:ℤ)^(w*(u.val+v.val)) * (a u * b v) i j := by
  simp only [Matrix.mul_apply, assemble, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.mul_add, pow_add]
  ring

/-- Any subtotal in one pair of slices fits the exact integer range of a
    53-bit significand under the displayed per-dot budget. -/
theorem channel_bound (w K : ℕ) (budget : (K:ℤ)*(2^w-1)^2 < 2^53)
    (a b : Fin n → ℤ) (S : Finset (Fin n)) (len : S.card ≤ K)
    (ha : ∀ k ∈ S, |a k| < 2^w) (hb : ∀ k ∈ S, |b k| < 2^w) :
    |∑ k ∈ S, a k*b k| < (2:ℤ)^53 := by
  apply lt_of_le_of_lt _ budget
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _k ∈ S, ((2:ℤ)^w-1)^2 := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [abs_mul, sq]
      have hx := ha k hk
      have hy := hb k hk
      exact mul_le_mul (by omega) (by omega) (abs_nonneg _) (by have := abs_nonneg (a k); omega)
    _ = (S.card:ℤ)*(2^w-1)^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast len) (sq_nonneg _)

def low (w : ℕ) (x : ℤ) : ℤ := x.tmod (2^w)

/-- All channels except the low-low channel. -/
def head (w : ℕ) (x y : ℤ) : ℤ :=
  (x-low w x)*y + low w x*(y-low w y)

def hits (w : ℕ) (a b : Fin n → ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun k => low w (a k) ≠ 0 ∧ low w (b k) ≠ 0)

theorem low_cap (w : ℕ) (x : ℤ) : |low w x| ≤ 2^w-1 := by
  have pos : (0:ℤ) < 2^w := by positivity
  have := Int.tmod_lt_of_pos x pos
  have := Int.lt_tmod_of_pos x pos
  rw [low,abs_le]
  omega

theorem omitted_bound (w : ℕ) (a b : Fin n → ℤ) :
    |(∑ k, a k*b k) - ∑ k, head w (a k) (b k)| ≤
      ((hits w a b).card:ℤ)*(2^w-1)^2 := by
  have exactTail : (∑ k, a k*b k) - ∑ k, head w (a k) (b k) =
      ∑ k ∈ hits w a b, low w (a k)*low w (b k) := by
    rw [← Finset.sum_sub_distrib, hits, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    have eq : a k*b k - head w (a k) (b k) = low w (a k)*low w (b k) := by
      unfold head
      ring
    rw [eq]
    by_cases l : low w (a k) = 0 <;> by_cases h : low w (b k) = 0 <;> simp [l,h]
  rw [exactTail]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _k ∈ hits w a b, ((2:ℤ)^w-1)^2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul, sq]
      exact mul_le_mul (low_cap w _) (low_cap w _) (abs_nonneg _)
        ((abs_nonneg _).trans (low_cap w (a k)))
    _ = _ := by simp

/-- If the proposed endpoints contain the full tail interval, the low-low
    products need not be evaluated. Failure of this sufficient test requires
    a different calculation and makes no claim about the proposed endpoints. -/
theorem enclosed_without_low (w : ℕ) (a b : Fin n → ℤ) (l u : ℤ)
    (hl : l ≤ (∑ k, head w (a k) (b k)) - ((hits w a b).card:ℤ)*(2^w-1)^2)
    (hu : (∑ k, head w (a k) (b k)) + ((hits w a b).card:ℤ)*(2^w-1)^2 ≤ u) :
    l ≤ ∑ k, a k*b k ∧ (∑ k, a k*b k) ≤ u := by
  have := abs_le.mp (omitted_bound w a b)
  omega

end Intval2Lean.SparseSplit
/-! Packed variant. We use nonnegative low fields here, including for negative
    right entries. This permits a one-sided rounding of left coefficients. -/
namespace Intval2Lean.SparseSplit.Packed

open SparsePoint
open RadixProduct (Rows model pack)
open PackedInterval (pack_sub pack_add)

noncomputable section

variable {m n p : ℕ} (s : Layout p) (w : ℕ) (b : Fin n → ℕ)

def lowDigit (x : ℕ) (j : Fin p) : ℤ :=
  (((x >>> (s.stride*j.val)) % 2^w : ℕ) : ℤ)

def lowWord (x : ℕ) : ℤ := Int.ofNat (x &&& s.mask w)

theorem lowWord_eq (hw : w ≤ s.r) (x : ℕ) :
    lowWord s w x = pack s.base (lowDigit s w x) := by
  rw [lowWord, s.mask_eq]
  exact ConvolutionBlock.repeat_and_pack s.stride w (by have := s.fit; unfold Layout.stride; omega) x p

def changeCoeffs (f : ℤ → ℤ) (xs : SparsePoint.Terms n) : SparsePoint.Terms n :=
  xs.map fun x => (f x.1,x.2)

def down (x : ℤ) := x - x % (2^w)
def up (x : ℤ) := x + (-x) % (2^w)

private theorem gather_nonneg {g : Fin n → ℤ} (hg : ∀ i, 0 ≤ g i)
    (is : List (Fin n)) : 0 ≤ gather g is := by
  induction is with
  | nil => exact le_rfl
  | cons i is ih => exact add_nonneg (hg i) ih

private theorem eval_mono {g : Fin n → ℤ} (hg : ∀ i, 0 ≤ g i)
    {f h : ℤ → ℤ} (le : ∀ x, f x ≤ h x) (xs : SparsePoint.Terms n) :
    eval g (changeCoeffs f xs) ≤ eval g (changeCoeffs h xs) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨a,is⟩ := x
    exact add_le_add (mul_le_mul_of_nonneg_right (le a) (gather_nonneg hg is)) ih

/-- In one lane write the right number as (y-v)+v with v ≥ 0.
    Keep a*(y-v) and bound a*v using the adjacent multiples of 2^w. -/
def lane (xs ys : SparsePoint.Terms n) (j : Fin p) : ℤ :=
  eval (fun k => s.digitAt s.r (b k) j - lowDigit s w (b k) j) xs +
  eval (fun k => lowDigit s w (b k) j) ys

def score (xs ys : SparsePoint.Terms n) : ℤ :=
  eval (fun k => s.score s.r (b k) - lowWord s w (b k)) xs +
  eval (fun k => lowWord s w (b k)) ys

theorem score_eq (hw : w ≤ s.r) (xs ys : SparsePoint.Terms n) :
    score s w b xs ys = pack s.base (lane s w b xs ys) := by
  simp only [score, s.score_eq _ _ s.fit, lowWord_eq s w hw, ← pack_sub, eval_pack, ← pack_add]
  rfl

theorem bracket (xs : SparsePoint.Terms n) (j : Fin p) :
    lane s w b xs (changeCoeffs (down w) xs) j ≤ eval (fun k => rhs s b k j) xs ∧
    eval (fun k => rhs s b k j) xs ≤ lane s w b xs (changeCoeffs (up w) xs) j := by
  let g (k : Fin n) := lowDigit s w (b k) j
  have hg (k) : 0 ≤ g k := by unfold g lowDigit; positivity
  have l : eval g (changeCoeffs (down w) xs) ≤ eval g (changeCoeffs id xs) :=
    eval_mono hg (fun x => sub_le_self x (Int.emod_nonneg _ (by positivity))) xs
  have u : eval g (changeCoeffs id xs) ≤ eval g (changeCoeffs (up w) xs) :=
    eval_mono hg (fun x => le_add_of_nonneg_right (Int.emod_nonneg _ (by positivity))) xs
  have eq : changeCoeffs id xs = xs := by simp [changeCoeffs]
  rw [eq] at l u
  have split : eval (fun k => rhs s b k j) xs =
      eval (fun k => s.digitAt s.r (b k) j - g k) xs + eval g xs := by
    simp only [← row_apply, mul_sub, Finset.sum_sub_distrib, rhs]
    rw [sub_add_cancel]
  rw [split]
  exact ⟨add_le_add le_rfl l, add_le_add le_rfl u⟩

def room (xs ys : SparsePoint.Terms n) : Prop :=
  mass xs * (2^s.r + 2^w) + mass ys * 2^w < 2^s.t

instance (xs ys : SparsePoint.Terms n) : Decidable (room s w xs ys) := by
  unfold room
  infer_instance

theorem lane_cap (xs ys : SparsePoint.Terms n) (ok : room s w xs ys) (j : Fin p) :
    |lane s w b xs ys j| < 2^s.t := by
  have hv (k) : |lowDigit s w (b k) j| ≤ (2:ℤ)^w := by
    unfold lowDigit
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.mod_lt _ (show 0 < 2^w by positivity)).le
  have h (k) : |s.digitAt s.r (b k) j - lowDigit s w (b k) j| ≤ 2^s.r + 2^w :=
    (abs_sub ..).trans (add_le_add (s.digit_cap _ _ _) (hv k))
  unfold room at ok
  exact (abs_add_le ..).trans_lt ((add_le_add (eval_cap h xs) (eval_cap hv ys)).trans_lt
    (by exact_mod_cast ok))

def checkRow (x : Row n) : Bool :=
  let lo := changeCoeffs (down w) x.terms
  let hi := changeCoeffs (up w) x.terms
  decide (room s w x.terms lo) && decide (room s w x.terms hi) &&
    s.unsigned (score s w b x.terms lo - s.score s.t x.lo) &&
    s.unsigned (s.score s.t x.hi - score s w b x.terms hi)

theorem checked (hw : w ≤ s.r) (x : Row n) (ok : checkRow s w b x = true) (j : Fin p) :
    s.digitAt s.t x.lo j ≤ ∑ k, coeff x.terms k * rhs s b k j ∧
      (∑ k, coeff x.terms k * rhs s b k j) ≤ s.digitAt s.t x.hi j := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, score_eq s w b hw,
    s.score_eq _ _ (le_refl _), ← pack_sub] at ok
  obtain ⟨⟨⟨sl,su⟩,hl⟩,hu⟩ := ok
  have low (i) : |lane s w b x.terms (changeCoeffs (down w) x.terms) i -
      s.digitAt s.t x.lo i| < 2^(s.t+1) := by
    rw [pow_succ]
    exact (abs_sub ..).trans_lt
      (by have := lane_cap s w b _ _ sl i; have := s.digit_cap s.t x.lo i; omega)
  have high (i) : |s.digitAt s.t x.hi i -
      lane s w b x.terms (changeCoeffs (up w) x.terms) i| < 2^(s.t+1) := by
    rw [pow_succ]
    exact (abs_sub ..).trans_lt
      (by have := lane_cap s w b _ _ su i; have := s.digit_cap s.t x.hi i; omega)
  rw [row_apply x.terms (fun k => rhs s b k j)]
  have h := bracket s w b x.terms j
  exact ⟨(sub_nonneg.mp (s.nonneg _ low hl j)).trans h.1,
    h.2.trans (sub_nonneg.mp (s.nonneg _ high hu j))⟩

theorem enclosed (rows : Rows m (Row n)) (da db : ℕ)
    (ha : 0 < da) (hb : 0 < db) (hw : w ≤ s.r)
    (ok : rows.data.all (checkRow s w b) = true)
    (X : Family (model (left rows) da)) (Y : Family (model (rhs s b) db)) :
    Encloses (boxes s rows da db) (X.val * Y.val) :=
  enclosed_of_rows s (rhs s b) rows da db ha hb
    (fun x hx => checked s w b hw x (List.all_eq_true.mp ok _ hx)) X Y

end
end Intval2Lean.SparseSplit.Packed
