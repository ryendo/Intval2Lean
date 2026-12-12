import Intval2Lean.Quad
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Intval2Lean.Quad

def vfill {n : ℕ} (a : Box) : Fin n → Box := fun _ => a
def vjoin {n k} (a : Fin n → Box) (b : Fin k → Box) (i : Fin (n+k)) := Sum.elim a b (finSumFinEquiv.symm i)
theorem vjoin_fill {n k : ℕ} (a : Box) : vjoin (vfill (n:=n) a) (vfill (n:=k) a) = vfill a := by
  funext i
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> simp [vjoin,vfill]
abbrev Away (b : Box) := 0 < b.lo ∨ b.hi < 0
abbrev Regular {n} (b : Fin n → Box) := ∀ j, Away (b j)
theorem regular_join {n k} {a : Fin n → Box} {b : Fin k → Box} (ha : Regular a) (hb : Regular b) :
    Regular (vjoin a b) := by
  intro i
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> simp only [vjoin,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] <;> first | apply ha | apply hb

private theorem nonzero {b : Box} {y : ℝ} (h : b.Holds y) (ok : Away b) : y ≠ 0 := by
  rcases ok with p|q
  · exact ne_of_gt ((by exact_mod_cast p : (0:ℝ)<b.lo).trans_le h.1)
  · exact ne_of_lt (h.2.trans_lt (by exact_mod_cast q : (b.hi:ℝ)<0))

abbrev DivEntry {m n} (a : Boxes m n) (b : Fin n → Box) (s : Boxes m n) :=
  ∀ i j x y, (a i j).Holds x → (b j).Holds y → (s i j).Holds (x/y)
theorem div_fill {m n} (a b s : Box) (ok : Away b) (h : Box.MulOK a ⟨b.hi⁻¹,b.lo⁻¹⟩ s) :
    DivEntry (fill (m:=m) (n:=n) a) (vfill b) (fill s) := by
  intro _ _ x y hx hy
  have inv : (Box.mk b.hi⁻¹ b.lo⁻¹).Holds y⁻¹ := by
    simp only [Box.Holds,Rat.cast_inv]
    rcases ok with hp|hn
    · have p : (0:ℝ)<b.lo := by exact_mod_cast hp
      exact ⟨inv_anti₀ (p.trans_le hy.1) hy.2, inv_anti₀ p hy.1⟩
    · have p : (b.hi:ℝ)<0 := by exact_mod_cast hn
      exact ⟨(inv_le_inv_of_neg p (hy.2.trans_lt p)).2 hy.2,
        (inv_le_inv_of_neg (hy.2.trans_lt p) (hy.1.trans_lt (hy.2.trans_lt p))).2 hy.1⟩
  simpa [fill,div_eq_mul_inv] using Box.holds_mul hx inv h
theorem div_zero {m n} (b : Fin n → Box) : DivEntry (fill (m:=m) zeroBox) b (fill zeroBox) := by
  intro i j x y hx _
  have hz : x=0 := le_antisymm (by simpa [fill,zeroBox] using hx.2) (by simpa [fill,zeroBox] using hx.1)
  simp [hz,fill,zeroBox,Box.Holds]
theorem div_join {u v w z} {a e : Boxes u w} {b f : Boxes u z} {c g : Boxes v w} {d h : Boxes v z}
    {l : Fin w → Box} {r : Fin z → Box} (pa : DivEntry a l e) (pb : DivEntry b r f)
    (pc : DivEntry c l g) (pd : DivEntry d r h) : DivEntry (join a b c d) (vjoin l r) (join e f g h) := by
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j
  · simpa [join,vjoin,Matrix.submatrix,Matrix.fromBlocks] using pa i j
  · simpa [join,vjoin,Matrix.submatrix,Matrix.fromBlocks] using pb i j
  · simpa [join,vjoin,Matrix.submatrix,Matrix.fromBlocks] using pc i j
  · simpa [join,vjoin,Matrix.submatrix,Matrix.fromBlocks] using pd i j

def diagBoxes {n} (v : Fin n → Box) : Boxes n n := fun i j => if i=j then v i else zeroBox
abbrev VectorValid {n} (v : Fin n → Box) := ∀ j, (v j).lo ≤ (v j).hi
theorem valid_vjoin {m n} {a : Fin m → Box} {b : Fin n → Box} (ha : VectorValid a) (hb : VectorValid b) :
    VectorValid (vjoin a b) := by
  intro i
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> simp only [vjoin,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] <;> first | apply ha | apply hb
theorem valid_diagonal {n} {v : Fin n → Box} (h : VectorValid v) : Valid (diagBoxes v) := by
  intro i j
  by_cases e : i=j
  · simpa [diagBoxes,e] using h j
  · simp [diagBoxes,e,zeroBox]

theorem diagonal_div {m n} {p s : Boxes m n} {v : Fin n → Box} (reg : Regular v) (h : DivEntry p v s)
    (A : Family p) (B : Family (diagBoxes v)) : B.val.det ≠ 0 ∧ Encloses s (A.val * B.val⁻¹) := by
  let d := fun j => B.val j j
  have hd j : (v j).Holds (d j) := by simpa [d,diagBoxes] using B.property j j
  have heq : B.val = Matrix.diagonal d := by
    ext i j
    by_cases e : i=j
    · subst j; simp [d]
    · have hz : zeroBox.Holds (B.val i j) := by simpa [diagBoxes,e] using B.property i j
      simpa [Matrix.diagonal_apply_ne _ e] using
        (le_antisymm (by simpa [zeroBox] using hz.2) (by simpa [zeroBox] using hz.1) : B.val i j = 0)
  have nz j := nonzero (hd j) (reg j)
  have inverse : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun j => (d j)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    simp [Matrix.diagonal_mul_diagonal,nz,Matrix.diagonal_one]
  rw [heq,Matrix.det_diagonal,inverse]
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun j _ => nonzero (hd j) (reg j)), ?_⟩
  intro i j
  simpa [Matrix.mul_diagonal,div_eq_mul_inv] using h i j _ _ (A.property i j) (hd j)

end Intval2Lean.Quad
