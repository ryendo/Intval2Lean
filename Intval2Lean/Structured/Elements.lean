/- Copyright 2026 Cavallina formalization contributors. Apache-2.0.
Adapted for the Intval2Lean namespace and pinned Lean toolchain. -/
import Intval2Lean.Structured.Index

set_option autoImplicit false
namespace Intval2Lean.Structured

structure Mesh where
  n : ℕ
  A : ℤ
  B : ℤ
  D : ℤ
  deriving Repr

def Mesh.dim (m : Mesh) := (m.n-1)*(m.n-2)/2
-- The origin and the two ends of the reference legs, with index 0 for prescribed zero.
structure Cell where
  o : ℕ
  p : ℕ
  q : ℕ
  deriving Repr

def node (n i j : ℕ) : ℕ :=
  if 0 < i ∧ 0 < j ∧ i+j < n then (i+j-2)*(i+j-1)/2 + i else 0

def up (n i j : ℕ) : Cell :=
  ⟨node n i j,node n (i+1) j,node n i (j+1)⟩
def down (n i j : ℕ) : Cell :=
  ⟨node n (i+1) (j+1),node n i (j+1),node n (i+1) j⟩
def cells (n : ℕ) : List Cell :=
  (List.range n).flatMap fun i =>
    ((List.range (n-i)).map (up n i)) ++ ((List.range (n-i-1)).map (down n i))

/-- Each row represents a linear functional on the three vertex values. -/
structure Row where
  c : Cell
  u : ℤ
  v : ℤ
  w : ℤ
  deriving Repr

def stiffRows (m : Mesh) : List Row :=
  (cells m.n).flatMap fun c =>
    [⟨c,-m.B,m.B,0⟩,⟨c,m.A-m.D,-m.A,m.D⟩]
def massRows (m : Mesh) : List Row :=
  (cells m.n).flatMap fun c =>
    [⟨c,1,0,0⟩,⟨c,0,1,0⟩,⟨c,0,0,1⟩,⟨c,1,1,1⟩]

variable {d r : ℕ}
def getZ (z : Fin d → ℤ) (i : ℕ) : ℤ :=
  if h : 0 < i ∧ i ≤ d then z ⟨i-1,by omega⟩ else 0
noncomputable def getR (x : Vec d) (i : ℕ) : ℝ :=
  if h : 0 < i ∧ i ≤ d then x ⟨i-1,by omega⟩ else 0

def Row.evalZ (a : Row) (z : Fin d → ℤ) :=
  a.u*getZ z a.c.o + a.v*getZ z a.c.p + a.w*getZ z a.c.q
noncomputable def Row.evalR (a : Row) (x : Vec d) :=
  (a.u:ℝ)*getR x a.c.o + a.v*getR x a.c.p + a.w*getR x a.c.q

noncomputable def squares (rows : List Row) (x : Vec d) : ℝ :=
  (rows.map fun a => (a.evalR x)^2).sum
def products (rows : List Row) (x y : Fin d → ℤ) : ℤ :=
  (rows.map fun a => a.evalZ x*a.evalZ y).sum

/-- Common scaling by 24 D B n² leaves every eigenvalue unchanged for D,B,n > 0. -/
noncomputable def energy (m : Mesh) (x : Vec m.dim) :=
  12 * (m.n:ℝ)^2 * squares (stiffRows m) x
noncomputable def mass (m : Mesh) (x : Vec m.dim) :=
  (m.B:ℝ)^2 * squares (massRows m) x

noncomputable def eig (m : Mesh) (j : ℕ) := level (energy m) (mass m) j

noncomputable def combine (T : Fin r → Fin d → ℤ) : Vec r →ₗ[ℝ] Vec d where
  toFun x i := ∑ j, (T j i:ℝ)*x j
  map_add' x y := by ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' a x := by ext; simp [Finset.mul_sum,mul_left_comm]

private theorem eval_combine (a : Row) (T : Fin r → Fin d → ℤ) (x : Vec r) :
    a.evalR (combine T x) = ∑ i, (a.evalZ (T i):ℝ)*x i := by
  have h (k : ℕ) : getR (combine T x) k = ∑ i, (getZ (T i) k:ℝ)*x i := by
    by_cases e : 0 < k ∧ k ≤ d <;> simp [getR,getZ,e,combine]
  simp only [Row.evalR,Row.evalZ,h,Int.cast_add,Int.cast_mul,Finset.mul_sum,
    add_mul,Finset.sum_add_distrib,mul_assoc]

theorem squares_combine (rows : List Row) (T : Fin r → Fin d → ℤ) (x : Vec r) :
    squares rows (combine T x) =
      ∑ i, ∑ j, (products rows (T i) (T j):ℝ)*x i*x j := by
  induction rows with
  | nil => simp [squares,products]
  | cons a t ih =>
    change (a.evalR (combine T x))^2 + squares t (combine T x) = _
    rw [ih,eval_combine,sq,Finset.sum_mul]
    simp only [products,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,add_mul,
      Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem squares_nn (rows : List Row) (x : Vec d) : 0 ≤ squares rows x := by
  induction rows with
  | nil => simp [squares]
  | cons a t ih => exact add_nonneg (sq_nonneg (a.evalR x)) ih

theorem squares_zero (rows : List Row) : squares rows (0 : Vec d) = 0 := by
  have hz (k : ℕ) : getR (0 : Vec d) k = 0 := by unfold getR; split <;> rfl
  induction rows with
  | nil => rfl
  | cons a t ih =>
    change (a.evalR (0 : Vec d))^2 + squares t (0 : Vec d) = 0
    simp [Row.evalR,hz,ih]

def gram (m : Mesh) (T : Fin r → Fin m.dim → ℤ) (s t : ℤ) (i j : Fin r) : ℤ :=
  s * (12 * (m.n:ℤ)^2) * products (stiffRows m) (T i) (T j) -
  t * m.B^2 * products (massRows m) (T i) (T j)

theorem gram_eval (m : Mesh) (T : Fin r → Fin m.dim → ℤ) (s t : ℤ) (x : Vec r) :
    (s:ℝ)*energy m (combine T x) - (t:ℝ)*mass m (combine T x) =
      ∑ i, ∑ j, (gram m T s t i j:ℝ)*x i*x j := by
  simp only [energy,mass,squares_combine,gram,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
    Int.cast_pow,Int.cast_natCast,Finset.mul_sum,sub_mul,mul_assoc,Finset.sum_sub_distrib]

theorem certified (m : Mesh) (j : ℕ) (hd : m.dim < j+r)
    (L U S : ℤ) (hS : 0 < S)
    (P : Fin r → Fin m.dim → ℤ) (N : Fin j → Fin m.dim → ℤ)
    (hl : check (gram m P S L)) (hu : check (gram m N (-S) (-U))) :
    (L:ℝ)/S ≤ eig m j ∧ eig m j ≤ (U:ℝ)/S := by
  have hp : 0 < (S:ℝ) := by exact_mod_cast hS
  apply enclose (energy m) (mass m) (fun x => mul_nonneg (sq_nonneg _) (squares_nn _ x))
    j hd _ _ (combine P) (combine N)
  · intro x hx
    have h := strict_form _ hl x hx
    rw [← gram_eval] at h
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp]; linarith
  · intro x hx
    have h := strict_form _ hu x hx
    rw [← gram_eval,Int.cast_neg,Int.cast_neg] at h
    rw [div_mul_eq_mul_div,lt_div_iff₀ hp]; linarith
  · rw [energy,squares_zero,mul_zero]
  · rw [mass,squares_zero,mul_zero]

end Intval2Lean.Structured
