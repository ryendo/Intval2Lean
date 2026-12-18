import Intval2Lean.RadixProduct
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace Intval2Lean.SignProduct

open RadixProduct

/-- Unary signed code. The range hypothesis is essential for decoding. -/
def bit (a : ℕ) (x : ℤ) (u : Fin (2*a)) : ℤ :=
  if u.val < ((a:ℤ)+x).toNat then 1 else -1

theorem sign (a : ℕ) (x : ℤ) (u : Fin (2*a)) :
    bit a x u = 1 ∨ bit a x u = -1 := by
  unfold bit
  split <;> simp

theorem total {a : ℕ} {x : ℤ} (hx : |x| ≤ (a:ℤ)) :
    ∑ u, bit a x u = 2*x := by
  obtain ⟨l,h⟩ := abs_le.mp hx
  let r := ((a:ℤ)+x).toNat
  have hr : r ≤ 2*a := by unfold r; omega
  have card : (Finset.univ.filter (fun u : Fin (2*a) => u.val < r)).card = r := by
    have s : (∑ u : Fin (2*a), if u.val < r then (1:ℕ) else 0) =
        ∑ u ∈ Finset.range (2*a), if u < r then 1 else 0 :=
      Fin.sum_univ_eq_sum_range (fun u => if u < r then 1 else 0) _
    have eq : (Finset.range (2*a)).filter (· < r) = Finset.range r := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    simpa only [Finset.sum_boole, eq, Finset.card_range, Nat.cast_id] using s
  have e (u : Fin (2*a)) : bit a x u = 2 * (if u.val < r then (1:ℤ) else 0) - 1 := by
    unfold bit r
    split <;> decide
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, card,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  unfold r
  omega

variable {m p : ℕ} {ι : Type} [Fintype ι]

abbrev Bound {α β : Type} (X : Matrix α β ℤ) (a : ℕ) :=
  ∀ i k, |X i k| ≤ (a:ℤ)

def left (a b : ℕ) (X : Matrix (Fin m) ι ℤ) :
    Matrix (Fin m) (ι × Fin (2*a) × Fin (2*b)) ℤ :=
  fun i t => bit a (X i t.1) t.2.1

def right (a b : ℕ) (Y : Matrix ι (Fin p) ℤ) :
    Matrix (ι × Fin (2*a) × Fin (2*b)) (Fin p) ℤ :=
  fun t j => bit b (Y t.1 j) t.2.2

/-- The two independent sign coordinates give a factor of four for every dot product. -/
theorem decode {X : Matrix (Fin m) ι ℤ} {Y : Matrix ι (Fin p) ℤ}
    {a b : ℕ} (hx : Bound X a) (hy : Bound Y b) (i : Fin m) (j : Fin p) :
    (left a b X * right a b Y) i j = 4 * (X * Y) i j := by
  simp only [Matrix.mul_apply, left, right, Fintype.sum_prod_type, ← Finset.mul_sum,
    ← Finset.sum_mul, total (hx _ _), total (hy _ _)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem zero_iff {X : Matrix (Fin m) ι ℤ} {Y : Matrix ι (Fin p) ℤ}
    {a b : ℕ} (hx : Bound X a) (hy : Bound Y b) :
    left a b X * right a b Y = 0 ↔ X * Y = 0 := by
  constructor
  · intro h
    ext i j
    have e := decode hx hy i j
    rw [h, Matrix.zero_apply] at e
    rw [Matrix.zero_apply]
    omega
  · intro h
    ext i j
    rw [decode hx hy, h, Matrix.zero_apply, mul_zero]

variable {n r d : ℕ}

abbrev Checks (a b : ℕ) (X : Integers m n) (B : Integers n p)
    (U : Integers m r) (W : Integers r p) :=
  Bound (X.fromCols (-U)) a ∧ Bound (B.fromRows W) b ∧
  left a b (X.fromCols (-U)) * right a b (B.fromRows W) = 0

theorem check_iff {a b : ℕ} {X : Integers m n} {B : Integers n p}
    {U : Integers m r} {W : Integers r p}
    (hx : Bound (X.fromCols (-U)) a) (hy : Bound (B.fromRows W) b) :
    Checks a b X B U W ↔ X * B = U * W := by
  unfold Checks
  rw [zero_iff hx hy, Matrix.fromCols_mul_fromRows, Matrix.neg_mul, ← sub_eq_add_neg,
    sub_eq_zero]
  exact ⟨fun h => h.2.2, fun h => ⟨hx,hy,h⟩⟩

/-- Recombination uses only the submitted data. No condition on how the
digits or the right factors were chosen is needed for soundness. -/
theorem sound {A : Integers m n} {B : Integers n p} {C : Integers m p}
    (weights : Fin d → ℤ) (X : Fin d → Integers m n)
    (U : Fin d → Integers m r) (W : Fin d → Integers r p)
    (a b : Fin d → ℕ)
    (ha : A = ∑ t, weights t • X t)
    (hc : C = ∑ t, weights t • (U t * W t))
    (tests : ∀ t, Checks (a t) (b t) (X t) B (U t) (W t)) :
    A * B = C := by
  rw [ha, hc, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.smul_mul, (check_iff (tests t).1 (tests t).2.1).mp (tests t)]

/-- For a proposed decomposition with validated bounds the exact digit
products always give passing sign tests. -/
theorem complete {X : Integers m n} {B : Integers n p}
    {U : Integers m r} {W : Integers r p} {a b : ℕ}
    (hx : Bound (X.fromCols (-U)) a) (hy : Bound (B.fromRows W) b)
    (eq : X * B = U * W) : Checks a b X B U W :=
  (check_iff hx hy).mpr eq

/-- The plane products can be checked separately by `sound`, including
when the magnitudes of signed inputs grow with the dimension. -/
theorem recombine {e : ℕ} {A : Integers m n} {B : Integers n p} {C : Integers m p}
    (s : Fin d → ℤ) (t : Fin e → ℤ) (X : Fin d → Integers m n)
    (Y : Fin e → Integers n p) (Z : Fin d → Fin e → Integers m p)
    (ha : A = ∑ i, s i • X i) (hb : B = ∑ j, t j • Y j)
    (hc : C = ∑ i, ∑ j, (s i * t j) • Z i j)
    (h : ∀ i j, X i * Y j = Z i j) :
    A * B = C := by
  rw [ha, hb, hc, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.smul_mul, Matrix.mul_smul, h, mul_smul]

end Intval2Lean.SignProduct
