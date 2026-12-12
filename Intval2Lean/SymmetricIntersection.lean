import Intval2Lean.Dominance

namespace Intval2Lean
def symmetricIntersection {n} (p : Boxes n n) : Boxes n n := fun i j =>
  ⟨max (p i j).lo (p j i).lo, min (p i j).hi (p j i).hi⟩

theorem symmetric_mem {n} {p : Boxes n n} {A : Reals n n} (h : Encloses p A)
    (s : A.IsHermitian) : Encloses (symmetricIntersection p) A := by
  intro i j
  have e : A j i = A i j := by simpa using congrFun (congrFun s.eq i) j
  have t := h j i
  rw [e] at t
  simp only [symmetricIntersection, Box.Holds, Rat.cast_max, Rat.cast_min]
  exact ⟨max_le (h i j).1 t.1, le_min (h i j).2 t.2⟩
end Intval2Lean
