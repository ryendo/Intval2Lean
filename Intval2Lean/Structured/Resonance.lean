/- Copyright 2026 Cavallina formalization contributors. Apache-2.0.
Adapted for the Intval2Lean namespace and pinned Lean toolchain. -/
import Intval2Lean.Structured.Commutator

set_option autoImplicit false
/- A discrete mode on the triangle with angles 30,30,120 degrees. -/
namespace Intval2Lean.Structured.Rim
noncomputable section
def u (x : ℤ) : ℤ :=
  if x%6 = 1 ∨ x%6 = 2 then 1 else if x%6 = 4 ∨ x%6 = 5 then -1 else 0
def v (x : ℤ) : ℤ :=
  if x%4 = 1 then 1 else if x%4 = 3 then -1 else 0
theorem ur (i : ℤ) : u (i+1) + u (i-1) = u i := by
  unfold u
  split_ifs <;> omega
theorem vr (i : ℤ) : v (i+1) + v (i-1) = 0 := by
  unfold v
  split_ifs <;> omega
def mode (i j _k : ℤ) : ℝ := ((u i * v (i+j) - u (i+j) * v i : ℤ) : ℝ)
private theorem extend (i j k : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (h : 6 ∣ i+j+k) : cut mode i j k = mode i j k := by
  unfold cut
  split
  · rfl
  · have hz : i = 0 ∨ j = 0 ∨ k = 0 := by omega
    rcases hz with rfl|rfl|rfl
    · simp [mode,u,v]
    · simp [mode]
    · have hu : u (i+j) = 0 := by unfold u; split_ifs <;> omega
      have hv : v (i+j) = 0 := by unfold v; split_ifs <;> omega
      simp [mode,hu,hv]

theorem reduced (i j k : ℤ) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (h : 6 ∣ i+j+k) : Y mode i j k + Z mode i j k = mode i j k := by
  unfold Y Z
  rw [extend _ _ _ (by omega) (by omega) (by omega) (by omega),
      extend _ _ _ (by omega) (by omega) (by omega) (by omega),
      extend _ _ _ (by omega) (by omega) (by omega) (by omega),
      extend _ _ _ (by omega) (by omega) (by omega) (by omega)]
  unfold mode
  rw [show i+1+(j-1)=i+j by omega, show i-1+(j+1)=i+j by omega,
      show i+(j+1)=i+j+1 by omega,show i+(j-1)=i+j-1 by omega]
  norm_cast
  linarith only [congrArg (fun z => z*v (i+j)) (ur i),
    congrArg (fun z => z*u (i+j)) (vr i),
    congrArg (fun z => z*v i) (ur (i+j)),congrArg (fun z => z*u i) (vr (i+j))]

theorem exact_mode (n : ℤ) (hn : 6 ≤ n) (hd : 6 ∣ n) :
    (∃ i j k : ℤ, 0 < i ∧ 0 < j ∧ 0 < k ∧ i+j+k = n ∧ mode i j k ≠ 0) ∧
    ∀ i j k : ℤ, 0 < i → 0 < j → 0 < k → i+j+k = n →
      12*(n:ℝ)^2*H (-2) 6 6 mode i j k = 24*(n:ℝ)^2*G mode i j k := by
  constructor
  · refine ⟨1,1,n-2,by omega,by omega,by omega,by omega,?_⟩
    norm_num [mode,u,v]
  · intro i j k hi hj hk h
    have e := reduced i j k hi hj hk (by rw [h]; exact hd)
    unfold H G
    linarith only [congrArg (fun z => (n:ℝ)^2*z) e]
end
end Intval2Lean.Structured.Rim
