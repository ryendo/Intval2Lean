import Intval2Lean.IndexedCertificate

namespace Intval2Lean.Indexed
open Matrix
open scoped Matrix

variable {n : ℕ}

/-- If the restriction to a coordinate subspace vanishes, projection to its
complement is injective on every strictly negative subspace. -/
theorem neg_restriction (H : Reals n n) (s : Finset (Fin n))
    (h : ∀ i ∉ s, ∀ j ∉ s, H i j = 0) : negIndex H ≤ s.card := by
  obtain ⟨V, dim, hv⟩ := exists_finrank_eq_sigNeg_and_negDef H.toQuadraticForm'
  let L : V →ₗ[ℝ] (↥s → ℝ) := LinearMap.pi fun i : ↥s => (LinearMap.proj i.val).comp V.subtype
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra ne
    have ha := hv x ne
    simp only [QuadraticMap.restrict_apply, _root_.neg_apply, Matrix.toQuadraticForm',
      LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply'] at ha
    let v : Fin n → ℝ := x
    have zero (i) (hi : i ∈ s) : v i = 0 := congrFun hx (⟨i,hi⟩ : ↥s)
    have eq : v ⬝ᵥ H *ᵥ v = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ s
      · exact mul_eq_zero_of_left (zero i hi) _
      apply mul_eq_zero_of_right
      change ∑ j, H i j * v j = 0
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j ∈ s
      · exact mul_eq_zero_of_right _ (zero j hj)
      exact mul_eq_zero_of_left (h i hi j hj) _
    change 0 < -(v ⬝ᵥ H *ᵥ v) at ha
    simp [eq] at ha
  unfold negIndex
  rw [← dim]
  simpa only [Module.finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective inj

def path (t : ℚ) (e : Fin n → Box) : Boxes n n := fun i j =>
  if i=j then ⟨t,t⟩ else if i.val+1=j.val then e i
  else if j.val+1=i.val then e j else ⟨0,0⟩

theorem path_inhabited (t : ℚ) (e : Fin n → Box) (ok : ∀ i, (e i).lo ≤ (e i).hi) :
    Nonempty (SymmetricFamily (path t e)) := by
  apply inhabited_family
  intro i j
  by_cases a : i=j
  · subst j; simp [path]
  by_cases b : i.val+1=j.val
  · have d : j.val+1 ≠ i.val := by omega
    simpa [path,a,Ne.symm a,b,d] using ok i
  by_cases c : j.val+1=i.val
  · simpa [path,a,Ne.symm a,b,c] using ok j
  simp [path,a,Ne.symm a,b,c]

def oddIndices (n : ℕ) := Finset.univ.filter fun i : Fin n => i.val % 2 = 1

theorem path_middle (t : ℚ) (e : Fin n → Box) (k : Fin n)
    (hl : (oddIndices n).card ≤ k.val) (hu : (oddIndices n).card ≤ n-1-k.val)
    (A : SymmetricFamily (path t e)) : RankedEigenvalue A.val 1 k ⟨t,t⟩ := by
  have hz (i) (hi : i ∉ oddIndices n) (j) (hj : j ∉ oddIndices n) :
      A.val i j = ((t:ℝ) • (1 : Reals n n)) i j := by
    have mem := A.property.1 i j
    by_cases a : i=j
    · subst j
      simp [path,Box.Holds] at mem
      simpa using le_antisymm mem.2 mem.1
    simp only [oddIndices,Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
    have b : i.val+1 ≠ j.val := by omega
    have c : j.val+1 ≠ i.val := by omega
    simp [path,a,b,c,Box.Holds] at mem
    simpa [a] using le_antisymm mem.2 mem.1
  apply ranked_of_inertia A.property.2 Matrix.PosDef.one
  · exact (neg_restriction _ _ (fun i hi j hj => sub_eq_zero.mpr (hz i hi j hj))).trans hl
  · exact (neg_restriction _ _ (fun i hi j hj => sub_eq_zero.mpr (hz i hi j hj).symm)).trans hu

#intval2lean_check path_middle
end Intval2Lean.Indexed
