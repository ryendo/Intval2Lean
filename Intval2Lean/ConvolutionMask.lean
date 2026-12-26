import Intval2Lean.ConvolutionBlock
import Intval2Lean.PackedInterval

namespace Intval2Lean.ConvolutionBlock

/-- Repeat a fixed nonnegative digit in a radix, least significant digit first. -/
def repeatDigit (b d : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 => d + b * repeatDigit b d p

private theorem repeat_formula (b d : ℕ) (hb : 1 < b) (p : ℕ) :
    (b-1)*repeatDigit b d p + d = b^p*d := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  induction p with
  | zero => simp [repeatDigit]
  | succ p ih =>
    simp only [repeatDigit, Nat.succ_sub_one, Nat.succ_eq_add_one] at *
    calc
      _ = (b+1)*(b*repeatDigit (b+1) d p + d) := by ring
      _ = _ := by rw [ih,pow_succ]; ring

/-- A supplied mask may be checked by one integer identity. -/
theorem repeat_checked {b d p m : ℕ} (hb : 1 < b)
    (h : (b-1)*m + d = b^p*d) : m = repeatDigit b d p := by
  have eq := Nat.add_right_cancel (h.trans (repeat_formula b d hb p).symm)
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < b-1) eq

private theorem repeat_digit {b d : ℕ} (hd : d < b) (p : ℕ) (j : Fin p) :
    digit b (repeatDigit b d p) j.val = d := by
  induction p with
  | zero => exact Fin.elim0 j
  | succ p ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [digit,repeatDigit,Nat.mod_eq_of_lt hd]
    · unfold digit
      rw [show (k.succ.val : ℕ) = k.val+1 from rfl, pow_succ', ← Nat.div_div_eq_div_mul]
      simp only [repeatDigit, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hd), Nat.div_eq_of_lt hd, Nat.zero_add]
      exact ih k

/-- Read the low narrow digit of a wide field. -/
theorem stride_digit {q k : ℕ} (hk : 0 < k) (x j : ℕ) :
    digit q x (j*k) = digit (q^k) x j % q := by
  have dvd : q ∣ q^k := dvd_pow_self q (by omega)
  simp [digit, ← pow_mul, Nat.mul_comm k j, Nat.mod_mod_of_dvd _ dvd]

theorem digit_and (w x y j : ℕ) :
    digit (2^w) (x &&& y) j = digit (2^w) x j &&& digit (2^w) y j := by
  simp only [digit, ← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

private theorem digit_shiftLeft (w d j x : ℕ) :
    digit (2^w) (x <<< (w*d)) (j+d) = digit (2^w) x j := by
  rw [Nat.shiftLeft_eq, pow_mul, Nat.mul_comm, digit_shift (by positivity), if_pos (by omega), Nat.add_sub_cancel]

/-- One equality of integers selects the central convolution digit of every
    output column. The layout mask is checked once for the entire matrix. -/
theorem masked_digits {w k p mask z e : ℕ} (hk : 0 < k)
    (hm : mask = repeatDigit ((2^w)^k) (2^w-1) p)
    (h : z &&& (mask <<< (w*(k-1))) = e <<< (w*(k-1))) (j : Fin p) :
    digit (2^w) z (j.val*k+(k-1)) = digit (2^w) e (j.val*k) := by
  have qpos : 0 < (2:ℕ)^w := by positivity
  have le : (2:ℕ)^w ≤ (2^w)^k := by
    calc
      _ = ((2:ℕ)^w)^1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right qpos hk
  have hd : 2^w-1 < (2^w)^k := by omega
  have digitmask : digit (2^w) mask (j.val*k) = 2^w-1 := by
    rw [hm, stride_digit hk, repeat_digit hd, Nat.mod_eq_of_lt (by omega)]
  have eq := congrArg (fun a => digit (2^w) a (j.val*k+(k-1))) h
  simp only [digit_and,digit_shiftLeft,digitmask] at eq
  have lt : digit (2^w) z (j.val*k+(k-1)) < 2^w := Nat.mod_lt _ qpos
  rwa [Nat.and_two_pow_sub_one_of_lt_two_pow lt] at eq

/-- Applying a repeated bit mask packs the extracted low bits of each field. -/
theorem repeat_and_pack (s w : ℕ) (fit : w ≤ s) (x p : ℕ) :
    ((x &&& repeatDigit (2^s) (2^w-1) p : ℕ) : ℤ) =
      RadixProduct.pack ((2:ℤ)^s) (fun j : Fin p => (((x >>> (s*j.val)) % 2^w : ℕ):ℤ)) := by
  have le : (2:ℕ)^w ≤ 2^s := Nat.pow_le_pow_right (by decide) fit
  have pos : 0 < (2:ℕ)^w := by positivity
  have lt : 2^w-1 < (2:ℕ)^s := by omega
  induction p generalizing x with
  | zero => simp [repeatDigit,RadixProduct.pack]
  | succ p ih =>
    let m := repeatDigit (2^s) (2^w-1) p
    let z := x &&& (2^w-1 + 2^s*m)
    have low : z % 2^s = x % 2^w := by
      simp only [z,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ fit)
    have high : z / 2^s = (x >>> s) &&& m := by
      change (x &&& (2^w-1 + 2^s*m)) / 2^s = _
      rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib]
      congr 1
      rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt, Nat.zero_add]
    change (z:ℤ) = _
    rw [← Nat.mod_add_div z (2^s),low,high,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      ih (x >>> s),RadixProduct.pack_succ]
    simp [Nat.mul_succ, Nat.add_comm, ← Nat.shiftRight_add]

/-- Select every central convolution digit in one bitwise operation. After
    subtracting the repeated guard, the resulting integer is the exact signed
    output score in the sparse output radix. -/
theorem selected_score {w k p mask z : ℕ} (hk : 0 < k) (f : Fin p → ℤ) (guard ones : ℤ)
    (hm : mask = repeatDigit ((2^w)^k) (2^w-1) p)
    (ho : ones = RadixProduct.pack (((2:ℤ)^w)^k) (fun _ : Fin p => 1))
    (hd : ∀ j : Fin p, (digit (2^w) z (j.val*k+(k-1)) : ℤ) = f j + guard) :
    (((z >>> (w*(k-1))) &&& mask : ℕ) : ℤ) - guard*ones =
      RadixProduct.pack (((2:ℤ)^w)^k) f := by
  have fit : w ≤ w*k := by simpa using Nat.mul_le_mul_left w hk
  rw [hm,ho,← pow_mul,repeat_and_pack _ _ fit]
  have shift (j : Fin p) :
      ((z >>> (w*(k-1)) >>> (w*k*j.val)) % 2^w : ℕ) = digit (2^w) z (j.val*k+(k-1)) := by
    simp only [digit,←pow_mul,←Nat.shiftRight_eq_div_pow,←Nat.shiftRight_add]
    congr 2; ring
  simp only [shift,hd,pow_mul]
  rw [PackedInterval.pack_add]
  have hg : RadixProduct.pack (((2:ℤ)^w)^k) (fun _ : Fin p => guard) =
      guard * RadixProduct.pack (((2:ℤ)^w)^k) (fun _ : Fin p => 1) := by
    simpa using PackedInterval.pack_scale (((2:ℤ)^w)^k) guard (fun _ : Fin p => 1)
  rw [hg]; ring

end Intval2Lean.ConvolutionBlock
