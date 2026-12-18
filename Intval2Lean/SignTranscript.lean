import Intval2Lean.SignProduct

namespace Intval2Lean.SignTranscript

open RadixProduct

abbrev Data (n : ℕ) := Fin n → Fin n → Bool

def encode {n} (a : Data n) : Integers n n :=
  fun i j => if a i j then 1 else -1

/-- One all-positive column, followed by single sign changes. -/
def tests (n : ℕ) : Matrix (Fin n) (Option (Fin n)) ℤ :=
  fun k j => if some k = j then -1 else 1

def fixed (n : ℕ) := (tests n).fromRows (-(tests n))

variable {n : ℕ}

theorem only_equal (a b : Data n) :
    (encode a).fromCols (encode b) * fixed n = 0 ↔ a = b := by
  unfold fixed
  rw [Matrix.fromCols_mul_fromRows, Matrix.mul_neg, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro eq
    funext i k
    have diff (x : Data n) :
        (encode x * tests n) i none - (encode x * tests n) i (some k) =
        2 * encode x i k := by
      simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single k]
      · simp [tests]
        ring
      · intro j _ h
        simp [tests,h]
      · simp
    have h := diff a
    rw [eq,diff] at h
    unfold encode at h
    cases ha : a i k <;> cases hb : b i k <;> simp_all
  · rintro rfl
    rfl

/-- A summary includes the query descriptions and the two separate
responses to each query. The witness itself need not be in the summary.
The mixing condition is only required for the chosen accepting runs. -/
theorem capacity {T : Type} [Fintype T] (summary : Data n → T)
    (accepts : Data n → Data n → Prop)
    (sound : ∀ a b, accepts a b → (encode a).fromCols (encode b) * fixed n = 0)
    (mix : ∀ a b, summary a = summary b → accepts a b) :
    2^(n*n) ≤ Fintype.card T := by
  have inj : Function.Injective summary := by
    intro a b e
    exact (only_equal a b).mp (sound a b (mix a b e))
  have h := Fintype.card_le_of_injective summary inj
  simpa only [Data, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul] using h

end Intval2Lean.SignTranscript
