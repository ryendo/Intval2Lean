import Intval2Lean.SignProduct

namespace Intval2Lean.SignSquare

variable {I J K : Type}

abbrev Signs (A : Matrix I J ℤ) := ∀ i j, A i j = 1 ∨ A i j = -1

/-- Replace zero by an outer product of two orthogonal balanced sign vectors.
Nonzero entries are copied verbatim. -/
def cell (x : ℤ) (u v : Bool × Bool) :=
  if x = 0 then (if u.1 = v.2 then (1:ℤ) else -1) else x

def expand (A : Matrix I J ℤ) : Matrix (I × Bool × Bool) (J × Bool × Bool) ℤ :=
  fun i j => cell (A i.1 j.1) i.2 j.2

theorem inner (x y : ℤ) (u v : Bool × Bool) :
    ∑ w : Bool × Bool, cell x u w * cell y w v = 4 * (x*y) := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    cases hu : u.1 <;> cases hv : v.2 <;>
    simp [Fintype.sum_prod_type, cell, hx, hy, hu, hv]

theorem entry [Fintype J] (A : Matrix I J ℤ) (B : Matrix J K ℤ)
    (i : I × Bool × Bool) (j : K × Bool × Bool) :
    (expand A * expand B) i j = 4 * (A*B) i.1 j.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => inner _ _ _ _

/-- Only paths through the middle part survive squaring. -/
def path (A : Matrix I J ℤ) (B : Matrix J K ℤ) : Matrix (I ⊕ J ⊕ K) (I ⊕ J ⊕ K) ℤ
  | .inl i, .inr (.inl j) => A i j
  | .inr (.inl j), .inr (.inr k) => B j k
  | _, _ => 0

def instanceMatrix (A : Matrix I J ℤ) (B : Matrix J K ℤ) := expand (path A B)

theorem signs {A : Matrix I J ℤ} {B : Matrix J K ℤ} (ha : Signs A) (hb : Signs B) :
    Signs (instanceMatrix A B) := by
  rintro ⟨i,u⟩ ⟨j,v⟩
  change cell (path A B i j) u v = 1 ∨ cell (path A B i j) u v = -1
  unfold cell
  split
  · split <;> simp
  · rename_i h
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp only [path] at h ⊢ <;> first | exact ha _ _ | exact hb _ _ | contradiction

theorem square_iff [Fintype I] [Fintype J] [Fintype K] (A : Matrix I J ℤ) (B : Matrix J K ℤ) :
    instanceMatrix A B * instanceMatrix A B = 0 ↔ A * B = 0 := by
  let M := path A B
  have mid (i : I) (k : K) :
      (M*M) (.inl i) (.inr (.inr k)) = (A*B) i k := by
    simp [M, Matrix.mul_apply, Fintype.sum_sum_type, path]
  constructor
  · intro eq
    ext i k
    have e := entry M M (.inl i, false, false) (.inr (.inr k), false, false)
    change expand M * expand M = 0 at eq
    simp only [eq, Matrix.zero_apply, mid] at e
    rw [Matrix.zero_apply]
    omega
  · intro eq
    have zero : M*M = 0 := by
      ext i k
      rcases i with i | (i | i) <;> rcases k with k | (k | k)
      all_goals first
        | rw [mid, eq, Matrix.zero_apply, Matrix.zero_apply]
        | simp [M, Matrix.mul_apply, Fintype.sum_sum_type, path]
    ext i k
    change (expand M * expand M) i k = 0
    rw [entry, zero, Matrix.zero_apply, mul_zero]

end Intval2Lean.SignSquare
