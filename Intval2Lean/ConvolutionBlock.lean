import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Bitwise

namespace Intval2Lean.ConvolutionBlock

/-- The `j`th natural digit, with the least significant digit at index zero. -/
def digit (base x j : Nat) : Nat := x / base^j % base

/-- A little-endian word of fixed length. -/
def word {k : Nat} (base : Nat) (a : Fin k → Nat) : Nat := ∑ t, a t * base ^ t.val

private theorem splitSum {ι : Type*} [Fintype ι] (a y : ι → Nat) (b j : Nat) :
    (∑ i, a i * (y i / b^j)) =
      (∑ i, a i * digit b (y i) j) + b * ∑ i, a i * ((y i / b^j) / b) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [digit]
  have e := Nat.mod_add_div (y i / b^j) b
  calc
    _ = a i * (y i / b^j % b + b * (y i / b^j / b)) := congrArg (a i * ·) e.symm
    _ = _ := by simp [Nat.mul_add, Nat.mul_left_comm]

/-- A linear combination of natural words acts digit by digit when the sum at
    every position fits in one digit. -/
theorem digit_sum_mul {ι : Type*} [Fintype ι] {b : Nat} (hb : 0 < b) (a y : ι → Nat)
    (room : ∀ j, (∑ i, a i * digit b (y i) j) < b) (j : Nat) :
    digit b (∑ i, a i * y i) j = ∑ i, a i * digit b (y i) j := by
  have quotient : ∀ t : Nat, (∑ i, a i * y i) / b^t = ∑ i, a i * (y i / b^t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      simp only [pow_succ, ← Nat.div_div_eq_div_mul]
      rw [ih, splitSum a y b t, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (room t), Nat.zero_add]
  unfold digit
  rw [quotient, splitSum a y b j, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (room j)]
  rfl

/-- Multiplication by a radix power shifts all digits by the exponent. -/
theorem digit_shift {b : Nat} (hb : 0 < b) (x t j : Nat) :
    digit b (b^t*x) j = if t ≤ j then digit b x (j-t) else 0 := by
  unfold digit
  split
  next h =>
    have e : j = t + (j-t) := by omega
    rw [show b^j = b^t * b^(j-t) by conv_lhs => rw [e,pow_add]]
    rw [Nat.mul_div_mul_left _ _ (Nat.pow_pos hb)]
  next h =>
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ t by omega)
    rw [hd,show j+1+d = j+(d+1) by omega,pow_add,Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.pow_pos hb),pow_succ',Nat.mul_assoc,Nat.mul_mod_right]

/-- Each column of `v` stores the `k` right coefficients in reverse order.
    At digit `j*k + k-1`, the product with `word base (a g)` selects exactly
    the inner products of column `j`. The other convolution windows may
    overlap. The single digit bound covers all of them, including the padding. -/
theorem central {G k base A B : Nat} (a : Fin G → Fin k → Nat) (v : Fin G → Nat)
    (ha : ∀ g t, a g t ≤ A) (hv : ∀ g d, digit base (v g) d ≤ B)
    (room : G*k*(A*B) < base) (j : Nat) :
    digit base (∑ g, word base (a g) * v g) (j*k + (k-1)) =
      ∑ g, ∑ t : Fin k, a g t * digit base (v g) (j*k + (k-1-t.val)) := by
  have hb : 0 < base := Nat.zero_lt_of_lt room
  let u (i : Fin G × Fin k) := a i.1 i.2
  let y (i : Fin G × Fin k) := base^i.2.val*v i.1
  have eq : (∑ g, word base (a g) * v g) = ∑ i, u i * y i := by
    rw [Fintype.sum_prod_type]
    simp [word,u,y,Finset.sum_mul,mul_assoc]
  rw [eq, digit_sum_mul hb u y]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro g _
    apply Finset.sum_congr rfl; intro t _
    have ht : t.val ≤ k-1 := by have := t.isLt; omega
    simp only [u,y,digit_shift hb,if_pos (show t.val ≤ j*k+(k-1) by omega),
      show j*k+(k-1)-t.val = j*k+(k-1-t.val) by omega]
  · intro z
    apply lt_of_le_of_lt _ room
    calc
      _ ≤ ∑ _i : Fin G × Fin k, A*B := by
        apply Finset.sum_le_sum; intro i _
        apply Nat.mul_le_mul (ha i.1 i.2)
        simp only [y,digit_shift hb]; split <;> simp [hv]
      _ = _ := by simp

/-- Add one low field before a tail of higher fields. -/
private theorem word_succ {n : Nat} (b : Nat) (a : Fin (n+1) → Nat) :
    word b a = a 0 + b * word b (fun i => a i.succ) := by
  simp [word, Fin.sum_univ_succ, Finset.mul_sum, pow_succ', Nat.mul_left_comm]

/-- Every digit in a packed word recovers the original field. Digits above
    the end of the word are zero. -/
theorem digit_word {n b : Nat} (hb : 0 < b) (a : Fin n → Nat)
    (h : ∀ i, a i < b) (j : Nat) :
    digit b (word b a) j = if hj : j < n then a ⟨j,hj⟩ else 0 := by
  induction n generalizing j with
  | zero => simp [word, digit]
  | succ n ih =>
    rw [word_succ]
    cases j with
    | zero => simp [digit, Nat.mod_eq_of_lt (h 0)]
    | succ j =>
      have shift : digit b (a 0 + b*word b (fun i => a i.succ)) (j+1) =
          digit b (word b (fun i => a i.succ)) j := by
        simp only [digit, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
          Nat.div_eq_of_lt (h 0), Nat.zero_add]
      rw [shift, ih (fun i => a i.succ) (fun i => h i.succ)]
      by_cases hj : j < n <;> simp [hj]

/-- A producer can certify a bound on every (possibly leading) field
    with one bitwise comparison to a word of repeated upper masks. -/
theorem bounded_by_mask {n w cap x mask : Nat} (hcap : cap < 2^w)
    (hm : mask = word (2^w) (fun _ : Fin n => cap)) (hx : x &&& mask = x) (j : Nat) :
    digit (2^w) x j ≤ cap := by
  have distrib : digit (2^w) (x &&& mask) j = digit (2^w) x j &&& digit (2^w) mask j := by
    simp only [digit, ← pow_mul, ← Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
  have bound : digit (2^w) x j &&& digit (2^w) mask j ≤ digit (2^w) mask j := Nat.and_le_right
  rw [← distrib,hx,hm,digit_word (Nat.pow_pos (by decide)) _ (fun _ => hcap)] at bound
  split at bound <;> omega

end Intval2Lean.ConvolutionBlock
