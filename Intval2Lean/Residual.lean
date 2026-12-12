import Intval2Lean.Quad
import Intval2Lean.Division

namespace Intval2Lean.Quad

def lowerMatrix {m n} (p : Boxes m n) : Reals m n := fun i j => ((p i j).lo:ℝ)
theorem lower_mem {m n} {p : Boxes m n} (h : Valid p) : Encloses p (lowerMatrix p) :=
  fun i j => ⟨le_rfl, by change ((p i j).lo:ℝ) ≤ (p i j).hi; exact_mod_cast h i j⟩

abbrev ColCap {m n} (p : Boxes m n) (r : ℚ) :=
  ∀ A : Reals m n, Encloses p A → ∀ j, ∑ i, |A i j| ≤ (r:ℝ)

theorem col_fill {m n : ℕ} (a : Box) (w r : ℚ) (cap : a.BoundedBy w) (ok : m*w ≤ r) :
    ColCap (fill (m:=m) (n:=n) a) r := by
  intro A ha j
  have h i : |A i j| ≤ (w:ℝ) := abs_le.mpr ⟨(by exact_mod_cast cap.1 : -(w:ℝ) ≤ a.lo).trans (ha i j).1,
    (ha i j).2.trans (by exact_mod_cast cap.2)⟩
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  exact hsum.trans (by exact_mod_cast ok)

theorem col_join {u v w z} {a : Boxes u w} {b : Boxes u z} {c : Boxes v w} {d : Boxes v z}
    {ra rb rc rd r : ℚ} (pa : ColCap a ra) (pb : ColCap b rb) (pc : ColCap c rc) (pd : ColCap d rd)
    (h : ra+rc ≤ r ∧ rb+rd ≤ r) : ColCap (join a b c d) r := by
  intro A hA j
  obtain ⟨ha,hb,hc,hd⟩ := holds_parts hA
  rw [← finSumFinEquiv.sum_comp (fun i => |A i j|), Fintype.sum_sum_type]
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases j with
  | inl j => exact (add_le_add (pa _ ha j) (pc _ hc j)).trans (by exact_mod_cast h.1)
  | inr j => exact (add_le_add (pb _ hb j) (pd _ hd j)).trans (by exact_mod_cast h.2)

theorem one_join {u v} {a : Boxes u u} {d : Boxes v v} (ha : Encloses a 1) (hd : Encloses d 1) :
    Encloses (join a (fill zeroBox) (fill zeroBox) d) 1 := by
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl i =>
    cases j with
    | inl j => simpa [join,Matrix.submatrix,Matrix.fromBlocks,Matrix.one_apply] using ha i j
    | inr j =>
      have ne : Fin.castAdd v i ≠ Fin.natAdd u j := by intro eq; have := congrArg Fin.val eq; simp at this; omega
      simp [join,Matrix.submatrix,Matrix.fromBlocks,Matrix.one_apply,fill,zeroBox,Box.Holds,ne]
  | inr i =>
    cases j with
    | inl j =>
      have ne : Fin.natAdd u i ≠ Fin.castAdd v j := by intro eq; have := congrArg Fin.val eq; simp at this; omega
      simp [join,Matrix.submatrix,Matrix.fromBlocks,Matrix.one_apply,fill,zeroBox,Box.Holds,ne]
    | inr j => simpa [join,Matrix.submatrix,Matrix.fromBlocks,Matrix.one_apply] using hd i j

/-- Residual certificate for a general, potentially nonsymmetric interval divisor. -/
theorem residual_div_rows {m n} (A : Reals m n) (B R : Reals n n) (X : Reals m n) (q : ℚ) (r : Fin m → ℚ)
    (contract : q < 1) (cap : ∀ j, ∑ i, |((1 : Reals n n)-B*R) i j| ≤ (q:ℝ))
    (res : ∀ i j, |(A*R-X*(B*R)) i j| ≤ (r i:ℝ)*(1-(q:ℝ))) :
    B.det ≠ 0 ∧ ∀ i j, |(A*B⁻¹-X) i j| ≤ (r i:ℝ) := by
  let C := B*R
  have hd : 0 < 1-(q:ℝ) := by exact_mod_cast (sub_pos.mpr contract)
  have dom (j : Fin n) : (1-(q:ℝ)) + ∑ i ∈ Finset.univ.erase j, |C i j| ≤ C j j := by
    have h := cap j
    change ∑ i, |((1 : Reals n n)-C) i j| ≤ (q:ℝ) at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
    have sumOff : ∑ i ∈ Finset.univ.erase j, |((1 : Reals n n)-C) i j| =
        ∑ i ∈ Finset.univ.erase j, |C i j| := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [(Finset.mem_erase.mp hi).1]
    rw [sumOff] at h
    simp only [Matrix.sub_apply,Matrix.one_apply_eq] at h
    linarith [le_abs_self (1-C j j)]
  have hn : C.det ≠ 0 := by
    apply det_ne_zero_of_sum_col_lt_diag
    intro j
    simp only [Real.norm_eq_abs]
    exact (lt_of_lt_of_le (by linarith : (∑ i ∈ Finset.univ.erase j, |C i j|) <
      (1-(q:ℝ)) + ∑ i ∈ Finset.univ.erase j, |C i j|) (dom j)).trans_le (le_abs_self _)
  have hb : B.det ≠ 0 := fun h => hn (by simp [C,Matrix.det_mul,h])
  refine ⟨hb, fun i j => peak_bound _ C i j hd dom (fun k => ?_)⟩
  simpa [C, Matrix.sub_mul, ← Matrix.mul_assoc, B.nonsing_inv_mul_cancel_right _ (isUnit_iff_ne_zero.mpr hb)] using res i k

theorem residual_div {m n} (A : Reals m n) (B R : Reals n n) (X : Reals m n) (q r : ℚ)
    (contract : q < 1) (cap : ∀ j, ∑ i, |((1 : Reals n n)-B*R) i j| ≤ (q:ℝ))
    (res : ∀ i j, |(A*R-X*(B*R)) i j| ≤ (r:ℝ)*(1-(q:ℝ))) :
    B.det ≠ 0 ∧ ∀ i j, |(A*B⁻¹-X) i j| ≤ (r:ℝ) := by
  let C := B*R
  have hd : 0 < 1-(q:ℝ) := by exact_mod_cast (sub_pos.mpr contract)
  have dom (j : Fin n) : (1-(q:ℝ)) + ∑ i ∈ Finset.univ.erase j, |C i j| ≤ C j j := by
    have h := cap j
    change ∑ i, |((1 : Reals n n)-C) i j| ≤ (q:ℝ) at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
    have sumOff : ∑ i ∈ Finset.univ.erase j, |((1 : Reals n n)-C) i j| =
        ∑ i ∈ Finset.univ.erase j, |C i j| := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [(Finset.mem_erase.mp hi).1]
    rw [sumOff] at h
    simp only [Matrix.sub_apply,Matrix.one_apply_eq] at h
    linarith [le_abs_self (1-C j j)]
  have hn : C.det ≠ 0 := by
    apply det_ne_zero_of_sum_col_lt_diag
    intro j
    simp only [Real.norm_eq_abs]
    exact (lt_of_lt_of_le (by linarith : (∑ i ∈ Finset.univ.erase j, |C i j|) <
      (1-(q:ℝ)) + ∑ i ∈ Finset.univ.erase j, |C i j|) (dom j)).trans_le (le_abs_self _)
  have hb : B.det ≠ 0 := fun h => hn (by simp [C,Matrix.det_mul,h])
  refine ⟨hb, fun i j => peak_bound _ C i j hd dom (fun k => ?_)⟩
  simpa [C, Matrix.sub_mul, ← Matrix.mul_assoc, B.nonsing_inv_mul_cancel_right _ (isUnit_iff_ne_zero.mpr hb)] using res i k

end Intval2Lean.Quad

namespace Intval2Lean.Quad

theorem finish_residual {m n} {p : Boxes m n} {b z : Boxes n n} {x s : Boxes m n}
    (A : Family p) (B : Family b) (R : Reals n n) (X : Reals m n) (hx : Encloses x X)
    {q r e : ℚ} {err radius : Box} (hz : Encloses z (1-B.val*R)) (hcap : ColCap z q)
    (he : Encloses (fill err) (A.val*R-X*(B.val*R)))
    (hs : EntryCert (·+·) x (fill radius) s)
    (ok : q < 1 ∧ err.BoundedBy e ∧ e ≤ r*(1-q) ∧ radius.lo ≤ -r ∧ r ≤ radius.hi) :
    B.val.det ≠ 0 ∧ Encloses s (A.val*B.val⁻¹) := by
  obtain ⟨contract,cap,errBound,lo,hi⟩ := ok
  have ub : (e:ℝ) ≤ (r:ℝ)*(1-(q:ℝ)) := by exact_mod_cast errBound
  obtain ⟨hb,h⟩ := residual_div A.val B.val R X q r contract (hcap _ hz) (fun i j =>
    (abs_le.mpr ⟨(by exact_mod_cast cap.1 : -(e:ℝ) ≤ err.lo).trans (he i j).1,
      (he i j).2.trans (by exact_mod_cast cap.2 : (err.hi:ℝ) ≤ e)⟩).trans ub)
  refine ⟨hb,fun i j => ?_⟩
  have hr := abs_le.mp (h i j)
  have hh := hs i j _ _ (hx i j) (show radius.Holds ((A.val*B.val⁻¹-X) i j) from
    ⟨(by exact_mod_cast lo : (radius.lo:ℝ) ≤ -(r:ℝ)).trans hr.1,
      hr.2.trans (by exact_mod_cast hi)⟩)
  change (s i j).Holds (X i j + ((A.val*B.val⁻¹) i j - X i j)) at hh
  rwa [add_comm (X i j), sub_add_cancel] at hh

def RowsOK {m n} (err radius : Boxes m n) (q : ℚ) (r : Fin m → ℚ) : Prop :=
  q < 1 ∧ ∀ i j, (err i j).BoundedBy (r i*(1-q)) ∧
      (radius i j).lo ≤ -r i ∧ r i ≤ (radius i j).hi

instance {m n} (err radius : Boxes m n) (q : ℚ) (r : Fin m → ℚ) :
    Decidable (RowsOK err radius q r) := by
  unfold RowsOK
  refine @instDecidableAnd _ _ (Rat.instDecidableLt _ _) ?_
  refine @Nat.decidableForallFin _ _ fun i => @Nat.decidableForallFin _ _ fun j => ?_
  exact @instDecidableAnd _ _ (Box.instDecidableBoundedBy _ _)
    (@instDecidableAnd _ _ (Rat.instDecidableLe _ _) (Rat.instDecidableLe _ _))

theorem finish_rows {m n} {p : Boxes m n} {b z : Boxes n n} {x s err radius : Boxes m n}
    (A : Family p) (B : Family b) (R : Reals n n) (X : Reals m n) (hx : Encloses x X)
    {q : ℚ} (r : Fin m → ℚ) (hz : Encloses z (1-B.val*R)) (hcap : ColCap z q)
    (he : Encloses err (A.val*R-X*(B.val*R)))
    (hs : EntryCert (·+·) x radius s)
    (ok : RowsOK err radius q r) :
    B.val.det ≠ 0 ∧ Encloses s (A.val*B.val⁻¹) := by
  obtain ⟨hb,h⟩ := residual_div_rows A.val B.val R X q r ok.1 (hcap _ hz) (fun i j =>
    abs_le.mpr ⟨(by exact_mod_cast (ok.2 i j).1.1 :
      -((r i:ℝ)*(1-(q:ℝ))) ≤ (err i j).lo).trans (he i j).1,
      (he i j).2.trans (by exact_mod_cast (ok.2 i j).1.2)⟩)
  refine ⟨hb,fun i j => ?_⟩
  have hr := abs_le.mp (h i j)
  have hh := hs i j _ _ (hx i j) (show (radius i j).Holds ((A.val*B.val⁻¹-X) i j) from
    ⟨(by exact_mod_cast (ok.2 i j).2.1 : ((radius i j).lo:ℝ) ≤ -(r i:ℝ)).trans hr.1,
      hr.2.trans (by exact_mod_cast (ok.2 i j).2.2)⟩)
  change (s i j).Holds (X i j + ((A.val*B.val⁻¹) i j - X i j)) at hh
  rwa [add_comm (X i j), sub_add_cancel] at hh

end Intval2Lean.Quad
