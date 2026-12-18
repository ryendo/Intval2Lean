import Intval2Lean.RadixProduct

namespace Intval2Lean.MomentProjection
open RadixProduct

/-- A projection check evaluates the nested product, without forming AB. -/
def Match {m n p} (A : Integers m n) (B : Integers n p) (C : Integers m p)
    (w : Fin p → ℤ) : Prop :=
  ∀ i, (∑ k, A i k * ∑ j, B k j * w j) = ∑ j, C i j * w j

theorem vanish {m n p} {A : Integers m n} {B : Integers n p} {C : Integers m p}
    {w : Fin p → ℤ} (h : Match A B C w) (i : Fin m) :
    ∑ j, ((A*B) i j - C i j) * w j = 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero, ← h i,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- One geometric projection suffices with a strict digit bound, even for
dense signed residuals. The projected scalars grow with the row length. -/
theorem radix {m n p} {A : Integers m n} {B : Integers n p} {C : Integers m p}
    (q : ℤ) (hq : 0 < q) (small : ∀ i j, |(A*B) i j - C i j| < q)
    (h : Match A B C (fun j => q ^ j.val)) : A*B = C := by
  ext i j
  apply eq_of_pack_eq hq ((A*B) i) (C i) (small i) _ j
  simpa only [pack, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using vanish h i

/-- Two short projections suffice if a strict separating threshold exists
between negative and positive entries in each residual row. The threshold
and even the orientation may vary by row. -/
theorem separated {m n p} {A : Integers m n} {B : Integers n p} {C : Integers m p}
    (w : Fin p → ℤ)
    (sep : ∀ i, ∃ a b : ℤ, ∀ j, (A*B) i j ≠ C i j →
      0 < ((A*B) i j - C i j) * (a * w j + b))
    (mass : Match A B C (fun _ => 1)) (moment : Match A B C w) : A*B = C := by
  ext i j
  obtain ⟨a,b,h⟩ := sep i
  let d := fun k => (A*B) i k - C i k
  have h₀ : ∑ k, d k = 0 := by simpa only [mul_one] using vanish mass i
  have h₁ : ∑ k, d k * w k = 0 := vanish moment i
  let t := fun k => d k * (a * w k + b)
  have total : ∑ k, t k = 0 := by
    simp only [t, mul_add, mul_left_comm (d _) a, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, h₀, h₁, mul_zero, zero_mul, add_zero]
  have pos (k) (_ : k ∈ Finset.univ) : 0 ≤ t k := by
    by_cases e : (A*B) i k = C i k
    · simp [t, d, e]
    exact (h k e).le
  by_contra ne
  exact (h j ne).ne' ((Finset.sum_eq_zero_iff_of_nonneg pos).mp total j (Finset.mem_univ _))

end Intval2Lean.MomentProjection
