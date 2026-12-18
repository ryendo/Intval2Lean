/- Copyright 2026 Cavallina formalization contributors. Apache-2.0.
Adapted for the Intval2Lean namespace and pinned Lean toolchain. -/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
/- A finite-dimensional index certificate. All comparison spaces are over the reals. -/
namespace Intval2Lean.Structured
abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n r : ℕ}

noncomputable def levels (K M : Vec n → ℝ) (j : ℕ) : Set ℝ :=
  {t | ∃ F : Vec j →ₗ[ℝ] Vec n, ∀ z, z ≠ 0 → K (F z) < t*M (F z)}

noncomputable def level (K M : Vec n → ℝ) (j : ℕ) := sInf (levels K M j)

/-- A positive subspace of the complementary dimension and a negative trial
space certify the j-th min–max threshold. Indices start at one. -/
theorem enclose (K M : Vec n → ℝ) (hm : ∀ z, 0 ≤ M z) (j : ℕ) (hd : n < j+r)
    (lo hi : ℝ) (P : Vec r →ₗ[ℝ] Vec n) (N : Vec j →ₗ[ℝ] Vec n)
    (hp : ∀ z, z ≠ 0 → lo*M (P z) < K (P z))
    (hn : ∀ z, z ≠ 0 → K (N z) < hi*M (N z))
    (hk : K 0 = 0) (h0 : M 0 = 0) :
    lo ≤ level K M j ∧ level K M j ≤ hi := by
  have up : hi ∈ levels K M j := ⟨N,hn⟩
  have low (t : ℝ) (ht : t ∈ levels K M j) : lo ≤ t := by
    obtain ⟨F,hF⟩ := ht
    by_contra! h
    let A : (Vec j × Vec r) →ₗ[ℝ] Vec n :=
      F.comp (LinearMap.fst ℝ _ _) - P.comp (LinearMap.snd ℝ _ _)
    have hiA : Function.Injective A := by
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨x,y⟩ he
      change F x - P y = 0 at he
      have eq := sub_eq_zero.mp he
      by_cases hx : x = 0
      · subst x
        rw [map_zero] at eq
        have hy : y = 0 := by
          by_contra hy
          have h' := hp y hy
          rw [← eq,hk,h0,mul_zero] at h'
          exact lt_irrefl _ h'
        rw [hy]; rfl
      · have hh := (hF x hx).trans_le (mul_le_mul_of_nonneg_right h.le (hm _))
        rw [eq] at hh
        by_cases hy : y = 0
        · rw [hy,map_zero,h0,hk,mul_zero] at hh
          exact (lt_irrefl _ hh).elim
        exact (not_lt_of_ge (hp y hy).le hh).elim
    have H := LinearMap.finrank_le_finrank_of_injective hiA
    rw [Module.finrank_prod] at H
    simp only [Vec,Module.finrank_pi,Fintype.card_fin] at H
    exact hd.not_ge H
  exact ⟨le_csInf ⟨_,up⟩ low,csInf_le ⟨lo,fun _ hb => low _ hb⟩ up⟩

def isum (f : Fin r → ℤ) := (List.ofFn f).sum

theorem isum_eq (f : Fin r → ℤ) : isum f = ∑ i, f i := by
  induction r with
  | zero => simp [isum]
  | succ r ih =>
    rw [Fin.sum_univ_succ, ← ih]
    simp [isum,List.ofFn_succ]

def excess (G : Fin r → Fin r → ℤ) (i : Fin r) :=
  4*G i i - isum (fun j => |G i j| + |G j i|)

def check (G : Fin r → Fin r → ℤ) : Bool :=
  (List.ofFn fun i => decide (0 < excess G i)).all id

private theorem term_bound (a : ℤ) (x y : ℝ) :
    -((|a|:ℤ):ℝ) * (x^2+y^2) ≤ 2*(a:ℝ)*x*y := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
    have ha : 0 ≤ (a:ℝ) := by exact_mod_cast h
    nlinarith only [mul_nonneg ha (sq_nonneg (x+y))]
  · rw [abs_of_nonpos h, Int.cast_neg]
    have ha : (a:ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg (x-y))]

theorem strict_form (G : Fin r → Fin r → ℤ) (hg : check G) (x : Vec r) (hx : x ≠ 0) :
    0 < ∑ i, ∑ j, (G i j:ℝ)*x i*x j := by
  have h (i : Fin r) : 0 < excess G i := by
    have hi := List.all_eq_true.mp hg (decide (0 < excess G i)) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    exact of_decide_eq_true hi
  have hp : 0 < ∑ i, (excess G i:ℝ)*x i^2 := by
    have hv (i : Fin r) : 0 < (excess G i:ℝ) := by exact_mod_cast h i
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! e; exact hx (funext e)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hv j).le (sq_nonneg _))
      ⟨i,Finset.mem_univ _,mul_pos (hv i) (sq_pos_of_ne_zero hi)⟩
  let f := fun i j => 2*(G i j:ℝ)*x i*x j +
      ((|G i j|:ℤ):ℝ)*x i^2 + ((|G j i|:ℤ):ℝ)*x i^2
  have hrow (i : Fin r) :
      (excess G i:ℝ)*x i^2 + ∑ j, f i j =
      4*(G i i:ℝ)*x i^2 + 2*∑ j, (G i j:ℝ)*x i*x j := by
    simp only [excess,isum_eq,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,
      Int.cast_add,f,Finset.sum_add_distrib,add_mul,sub_mul,Finset.sum_mul,Finset.mul_sum,
      mul_assoc]
    ring
  have diag (i : Fin r) : 4*(G i i:ℝ)*x i^2 ≤ f i i := by
    dsimp [f]
    have ha : (G i i:ℝ) ≤ ((|G i i|:ℤ):ℝ) := by exact_mod_cast le_abs_self (G i i)
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (x i))]
  have bound (i j : Fin r) : (if i=j then 2*(4*(G i i:ℝ)*x i^2) else 0) ≤ f i j + f j i := by
    by_cases e : i=j
    · subst j; rw [if_pos rfl]; linarith only [diag i]
    rw [if_neg e]
    dsimp [f]
    linarith only [term_bound (G i j) (x i) (x j),term_bound (G j i) (x j) (x i)]
  have hb := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => bound i j
  simp only [Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,Finset.sum_add_distrib] at hb
  rw [show (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j from Finset.sum_comm] at hb
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hrow i)
  simp only [Finset.sum_add_distrib] at hs
  simp only [← Finset.mul_sum] at hs hb
  linarith only [hb,hs,hp]
end Intval2Lean.Structured
