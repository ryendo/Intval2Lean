import Intval2Lean.ConvolutionBlock

namespace Intval2Lean.ConvolutionBlock

/-- A radix word whose coefficients may be negative. -/
def signedWord {n : Nat} (base : Nat) (x : Fin n → ℤ) : ℤ := ∑ i, x i * (base:ℤ)^i.val

private def shifted {L : Nat} (y : Fin L → ℤ) (t d : Nat) : ℤ :=
  if h : t ≤ d ∧ d-t < L then y ⟨d-t,h.2⟩ else 0

private theorem shifted_eq {L : Nat} (y : Fin L → ℤ) (t d : Nat) :
    shifted y t d = ∑ s : Fin L, if t+s.val = d then y s else 0 := by
  unfold shifted
  split
  next h =>
    have one (s : Fin L) : (t+s.val = d) ↔ s = ⟨d-t,h.2⟩ := by
      rw [Fin.ext_iff]; change (t+s.val=d) ↔ s.val=d-t; omega
    simp [one]
  next h =>
    have zero (s : Fin L) : t+s.val ≠ d := by have := s.isLt; omega
    simp [zero]

private def coefficient {G k L : Nat} (a : Fin G → Fin k → ℤ) (b : Fin G → Fin L → ℤ) (d : Nat) : ℤ :=
  ∑ g, ∑ t, a g t * shifted (b g) t.val d

private theorem expand {G k L : Nat} (q : Nat) (a : Fin G → Fin k → ℤ) (b : Fin G → Fin L → ℤ) :
    (∑ g, signedWord q (a g) * signedWord q (b g)) =
      signedWord q (fun d : Fin (k+L-1) => coefficient a b d.val) := by
  symm
  unfold signedWord coefficient
  simp_rw [Finset.sum_mul,shifted_eq,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro g _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  let d : Fin (k+L-1) := ⟨t.val+s.val, by have := t.isLt; have := s.isLt; omega⟩
  have one (z : Fin (k+L-1)) : t.val+s.val = z.val ↔ z = d := by simp [Fin.ext_iff,d,eq_comm]
  simp [one,mul_ite,ite_mul,d,pow_add]; ring

private theorem coefficient_bound {G k L A B H : Nat} (a : Fin G → Fin k → ℤ) (b : Fin G → Fin L → ℤ)
    (ha : ∀ g t, |a g t| ≤ (A:ℤ)) (hb : ∀ g s, |b g s| ≤ (B:ℤ)) (room : G*k*(A*B) ≤ H) (d : Nat) :
    |coefficient a b d| ≤ (H:ℤ) := by
  unfold coefficient
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _g : Fin G, ∑ _t : Fin k, (A:ℤ)*B := by
      apply Finset.sum_le_sum; intro g _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum; intro t _
      have hs : |shifted (b g) t.val d| ≤ (B:ℤ) := by unfold shifted; split <;> simp [hb]
      rw [abs_mul]; exact mul_le_mul (ha g t) hs (abs_nonneg _) (Int.natCast_nonneg _)
    _ = (G:ℤ)*k*(A*B) := by simp; ring
    _ ≤ _ := by exact_mod_cast room

/-- The same bias that prevents carries makes the whole signed convolution nonnegative. -/
theorem guarded_nonnegative {G k L base A B H : Nat} (a : Fin G → Fin k → ℤ) (b : Fin G → Fin L → ℤ)
    (ha : ∀ g t, |a g t| ≤ (A:ℤ)) (hb : ∀ g s, |b g s| ≤ (B:ℤ))
    (capacity : G*k*(A*B) ≤ H) :
    0 ≤ (∑ g, signedWord base (a g)*signedWord base (b g)) +
      (H:ℤ)*signedWord base (fun _ : Fin (k+L-1) => 1) := by
  rw [expand]; simp only [signedWord,one_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_nonneg; intro d _
  rw [← add_mul]
  have hc := abs_le.mp (coefficient_bound a b ha hb capacity d.val)
  exact mul_nonneg (by omega) (pow_nonneg (Int.natCast_nonneg _) _)

/-- Add one signed bias to every coefficient of an entire convolution, then
    read precisely the requested coefficient as an ordinary natural digit. -/
private theorem signed_digit_cast {G k L base A B H : Nat} (a : Fin G → Fin k → ℤ) (b : Fin G → Fin L → ℤ)
    (ha : ∀ g t, |a g t| ≤ (A:ℤ)) (hb : ∀ g s, |b g s| ≤ (B:ℤ))
    (capacity : G*k*(A*B) ≤ H) (room : 2*H < base) (d : Fin (k+L-1)) :
    (digit base (((∑ g, signedWord base (a g)*signedWord base (b g)) +
        (H:ℤ)*signedWord base (fun _ : Fin (k+L-1) => 1)).toNat) d.val : ℤ) =
      (H:ℤ)+coefficient a b d.val := by
  let c (z : Fin (k+L-1)) : ℤ := H + coefficient a b z.val
  have cz (z) : 0 ≤ c z ∧ c z < (base:ℤ) := by
    have h := abs_le.mp (coefficient_bound a b ha hb capacity z.val)
    dsimp [c]; omega
  have convert : ((∑ g, signedWord base (a g)*signedWord base (b g)) +
      (H:ℤ)*signedWord base (fun _ : Fin (k+L-1) => 1)) =
      (word base (fun z => (c z).toNat) : ℤ) := by
    rw [expand]; simp only [signedWord,word,Finset.mul_sum,← Finset.sum_add_distrib]
    push_cast
    apply Finset.sum_congr rfl; intro z _
    rw [Int.toNat_of_nonneg (cz z).1]; dsimp [c]; ring
  rw [convert,Int.toNat_natCast,digit_word (Nat.zero_lt_of_lt room) _
    (fun z => by have := cz z; omega)]
  simp only [d.isLt, dif_pos]
  exact Int.toNat_of_nonneg (cz d).1

/-- One output column occupies `k` fields of a right word in reverse order.
    A uniform bias across all convolution digits also handles signed inputs. -/
theorem signedCentral {G k p base A B H : Nat} (hk : 0 < k) (a : Fin G → Fin k → ℤ)
    (b : Fin G → Fin (p*k) → ℤ) (ha : ∀ g t, |a g t| ≤ (A:ℤ))
    (hb : ∀ g s, |b g s| ≤ (B:ℤ)) (capacity : G*k*(A*B) ≤ H) (room : 2*H < base) (j : Fin p) :
    (digit base (((∑ g, signedWord base (a g)*signedWord base (b g)) +
        (H:ℤ)*signedWord base (fun _ : Fin (k+p*k-1) => 1)).toNat) (j.val*k+(k-1)) : ℤ) =
      (H:ℤ)+∑ g, ∑ t : Fin k, a g t * b g ⟨j.val*k+(k-1-t.val), by
        have hj := Nat.mul_le_mul_right k j.isLt; rw [Nat.succ_mul] at hj; omega⟩ := by
  have hj := Nat.mul_le_mul_right k j.isLt; rw [Nat.succ_mul] at hj
  let d : Fin (k+p*k-1) := ⟨j.val*k+(k-1),by omega⟩
  rw [show j.val*k+(k-1) = d.val from rfl, signed_digit_cast a b ha hb capacity room d]
  congr 1
  unfold coefficient
  apply Finset.sum_congr rfl; intro g _
  apply Finset.sum_congr rfl; intro t _
  have ht := t.isLt
  have h : t.val ≤ d.val ∧ d.val-t.val < p*k := by dsimp [d]; omega
  unfold shifted
  rw [dif_pos h]
  congr 2
  apply Fin.ext
  dsimp [d]; omega

end Intval2Lean.ConvolutionBlock
