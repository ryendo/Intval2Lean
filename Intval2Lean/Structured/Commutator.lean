/- Copyright 2026 Cavallina formalization contributors. Apache-2.0.
Adapted for the Intval2Lean namespace and pinned Lean toolchain. -/
import Intval2Lean.Structured.Index

set_option autoImplicit false
/- Two-step walks on the positive barycentric lattice. Each direction preserves i+j+k.
   The three identities hold simultaneously at corners too. -/
namespace Intval2Lean.Structured.Rim
noncomputable section
abbrev Field3 := ℤ → ℤ → ℤ → ℝ
def cut (f : Field3) (i j k : ℤ) := if 0 < i ∧ 0 < j ∧ 0 < k then f i j k else 0
def X (f : Field3) (i j k : ℤ) := cut f (i+1) j (k-1) + cut f (i-1) j (k+1)
def Y (f : Field3) (i j k : ℤ) := cut f i (j+1) (k-1) + cut f i (j-1) (k+1)
def Z (f : Field3) (i j k : ℤ) := cut f (i+1) (j-1) k + cut f (i-1) (j+1) k

def edgeK (f : Field3) (i j k : ℤ) :=
  if k = 1 then cut f (i+1) (j-1) k - cut f (i-1) (j+1) k else 0
def edgeJ (f : Field3) (i j k : ℤ) :=
  if j = 1 then cut f (i-1) j (k+1) - cut f (i+1) j (k-1) else 0
def edgeI (f : Field3) (i j k : ℤ) :=
  if i = 1 then cut f i (j+1) (k-1) - cut f i (j-1) (k+1) else 0

variable (f : Field3) (i j k : ℤ) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
include hi hj hk
theorem xy : X (Y f) i j k - Y (X f) i j k = -edgeK f i j k := by
  have hi' : 0 < i+1 := by omega
  have hj' : 0 < j+1 := by omega
  have hk' : 0 < k+1 := by omega
  by_cases h : k = 1
  · subst k
    by_cases a : 1 < i <;> by_cases b : 1 < j <;>
      simp [X,Y,edgeK,cut,hi,hj,hi',hj',a,b]
  · have hkm : 1 < k := by omega
    by_cases a : 1 < i <;> by_cases b : 1 < j <;>
      simp [X,Y,edgeK,cut,hi,hj,hk,hi',hj',hk',h,hkm,a,b]
    all_goals ring

theorem xz : X (Z f) i j k - Z (X f) i j k = edgeI f i j k := by
  have hi' : 0 < i+1 := by omega
  have hj' : 0 < j+1 := by omega
  have hk' : 0 < k+1 := by omega
  by_cases h : i = 1
  · subst i
    by_cases a : 1 < k <;> by_cases b : 1 < j <;>
      simp [X,Z,edgeI,cut,hk,hj,hk',hj',a,b]
  · have hkm : 1 < i := by omega
    by_cases a : 1 < k <;> by_cases b : 1 < j <;>
      simp [X,Z,edgeI,cut,hi,hj,hk,hi',hj',hk',h,hkm,a,b]
    all_goals ring

theorem yz : Y (Z f) i j k - Z (Y f) i j k = -edgeJ f i j k := by
  have hi' : 0 < i+1 := by omega
  have hj' : 0 < j+1 := by omega
  have hk' : 0 < k+1 := by omega
  by_cases h : j = 1
  · subst j
    by_cases a : 1 < i <;> by_cases b : 1 < k <;>
      simp [Y,Z,edgeJ,cut,hi,hk,hi',hk',a,b]
    all_goals ring
  · have hkm : 1 < j := by omega
    by_cases a : 1 < i <;> by_cases b : 1 < k <;>
      simp [Y,Z,edgeJ,cut,hi,hj,hk,hi',hj',hk',h,hkm,a,b]
    all_goals ring

omit hi hj hk in
private theorem cut_sum (a b c d : ℝ) (x y z : ℤ) :
    cut (fun l m n => a*f l m n + b*X f l m n + c*Y f l m n + d*Z f l m n) x y z =
    a*cut f x y z + b*cut (X f) x y z + c*cut (Y f) x y z + d*cut (Z f) x y z := by
  unfold cut
  split <;> simp

def H (a b c : ℝ) (u : Field3) (x y z : ℤ) :=
  (2*(a+b+c))*u x y z + (-a)*X u x y z + (-b)*Y u x y z + (-c)*Z u x y z
def G (u : Field3) (x y z : ℤ) :=
  6*u x y z + 1*X u x y z + 1*Y u x y z + 1*Z u x y z

theorem commutator (a b c : ℝ) :
    H a b c (G f) i j k - G (H a b c f) i j k =
      (a-b)*edgeK f i j k + (b-c)*edgeJ f i j k + (c-a)*edgeI f i j k := by
  have e₁ := xy f i j k hi hj hk
  have e₂ := xz f i j k hi hj hk
  have e₃ := yz f i j k hi hj hk
  rw [show edgeK f i j k = -(X (Y f) i j k - Y (X f) i j k) by rw [e₁,neg_neg],
      ← e₂,show edgeJ f i j k = -(Y (Z f) i j k - Z (Y f) i j k) by rw [e₃,neg_neg]]
  have e := cut_sum f
  unfold X Y Z at e
  unfold H G X Y Z
  simp only [e]
  ring
end
end Intval2Lean.Structured.Rim
