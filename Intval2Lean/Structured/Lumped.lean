/- Copyright 2026 Cavallina formalization contributors. Apache-2.0.
Adapted for the Intval2Lean namespace and pinned Lean toolchain. -/
import Intval2Lean.Structured.Elements

set_option autoImplicit false
namespace Intval2Lean.Structured
def lumpRows (m : Mesh) : List Row :=
  (cells m.n).flatMap fun c =>
    [⟨c,2,0,0⟩,⟨c,0,2,0⟩,⟨c,0,0,2⟩]

noncomputable def lumpMass (m : Mesh) (x : Vec m.dim) :=
  (m.B:ℝ)^2 * squares (lumpRows m) x
noncomputable def lumpEig (m : Mesh) (j : ℕ) := level (energy m) (lumpMass m) j

theorem mass_identity (x y z : ℝ) :
    (2*x)^2+(2*y)^2+(2*z)^2-(x^2+y^2+z^2+(x+y+z)^2) =
      (x-y)^2+(y-z)^2+(z-x)^2 := by ring

theorem mass_compare (m : Mesh) (x : Vec m.dim) :
    mass m x ≤ lumpMass m x ∧ lumpMass m x ≤ 4 * mass m x := by
  unfold mass lumpMass
  rw [mul_left_comm 4]
  suffices hh : squares (massRows m) x ≤ squares (lumpRows m) x ∧
      squares (lumpRows m) x ≤ 4 * squares (massRows m) x from
    ⟨mul_le_mul_of_nonneg_left hh.1 (sq_nonneg _),mul_le_mul_of_nonneg_left hh.2 (sq_nonneg _)⟩
  unfold massRows lumpRows squares
  induction cells m.n with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons]
    simp only [Row.evalR,Int.cast_one,Int.cast_ofNat,Int.cast_zero,zero_mul,one_mul,zero_add,add_zero] at ih ⊢
    constructor
    · linarith only [ih.1, mass_identity (getR x a.o) (getR x a.p) (getR x a.q),
        sq_nonneg (getR x a.o-getR x a.p),sq_nonneg (getR x a.p-getR x a.q),
        sq_nonneg (getR x a.q-getR x a.o)]
    · linarith only [ih.2,sq_nonneg (getR x a.o + getR x a.p + getR x a.q)]

variable {r : ℕ}
def lumpGram (m : Mesh) (T : Fin r → Fin m.dim → ℤ) (s t : ℤ) (i j : Fin r) : ℤ :=
  s * (12 * (m.n:ℤ)^2) * products (stiffRows m) (T i) (T j) -
  t * m.B^2 * products (lumpRows m) (T i) (T j)

theorem lumpGram_eval (m : Mesh) (T : Fin r → Fin m.dim → ℤ) (s t : ℤ) (x : Vec r) :
    (s:ℝ)*energy m (combine T x) - (t:ℝ)*lumpMass m (combine T x) =
      ∑ i, ∑ j, (lumpGram m T s t i j:ℝ)*x i*x j := by
  simp only [energy,lumpMass,squares_combine,lumpGram,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
    Int.cast_pow,Int.cast_natCast,Finset.mul_sum,sub_mul,mul_assoc,Finset.sum_sub_distrib]

theorem certified_lumped (m : Mesh) (j : ℕ) (hd : m.dim < j+r)
    (L U S : ℤ) (hS : 0 < S)
    (P : Fin r → Fin m.dim → ℤ) (N : Fin j → Fin m.dim → ℤ)
    (hl : check (lumpGram m P S L)) (hu : check (lumpGram m N (-S) (-U))) :
    (L:ℝ)/S ≤ lumpEig m j ∧ lumpEig m j ≤ (U:ℝ)/S := by
  have hp : 0 < (S:ℝ) := by exact_mod_cast hS
  apply enclose (energy m) (lumpMass m) (fun x => mul_nonneg (sq_nonneg _) (squares_nn _ x))
    j hd _ _ (combine P) (combine N)
  · intro x hx
    have h := strict_form _ hl x hx
    rw [← lumpGram_eval] at h
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp]; linarith
  · intro x hx
    have h := strict_form _ hu x hx
    rw [← lumpGram_eval,Int.cast_neg,Int.cast_neg] at h
    rw [div_mul_eq_mul_div,lt_div_iff₀ hp]; linarith
  · rw [energy,squares_zero,mul_zero]
  · rw [lumpMass,squares_zero,mul_zero]


theorem lump_upper (m : Mesh) (j : ℕ) (hj : 0 < j)
    (U S : ℤ) (hS : 0 < S) (N : Fin j → Fin m.dim → ℤ)
    (hu : check (lumpGram m N (-S) (-U))) :
    lumpEig m j ≤ (U:ℝ)/S := by
  have hp : 0 < (S:ℝ) := by exact_mod_cast hS
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro t ⟨F,hF⟩
    have hn : (fun _ : Fin j => (1:ℝ)) ≠ 0 := by
      intro he
      exact one_ne_zero (congrFun he ⟨0,hj⟩)
    have h := hF _ hn
    by_contra! ht
    have he (z : Vec m.dim) : 0 ≤ energy m z :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (squares_nn _ z)
    have hm (z : Vec m.dim) : 0 ≤ lumpMass m z := mul_nonneg (sq_nonneg _) (squares_nn _ z)
    exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg ht.le (hm _)).trans (he _)) h)
  · refine ⟨combine N,?_⟩
    intro x hx
    have h := strict_form _ hu x hx
    rw [← lumpGram_eval,Int.cast_neg,Int.cast_neg] at h
    rw [div_mul_eq_mul_div,lt_div_iff₀ hp]; linarith

end Intval2Lean.Structured
