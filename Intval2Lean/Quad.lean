import Intval2Lean.Matrix
import Mathlib.Data.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic

namespace Intval2Lean.Quad

abbrev Grid (m n : ℕ) (α : Type) := Matrix (Fin m) (Fin n) α
def fill {m n} (s : Box) : Boxes m n := fun _ _ => s

structure Parts (u v w z : ℕ) (α : Type) where
  tl : Grid u w α
  tr : Grid u z α
  bl : Grid v w α
  br : Grid v z α

def join {u v w z α} (a : Grid u w α) (b : Grid u z α) (c : Grid v w α) (d : Grid v z α) :
    Grid (u+v) (w+z) α :=
  (Matrix.fromBlocks a b c d).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

def parts {u v w z α} (a : Grid (u+v) (w+z) α) : Parts u v w z α :=
  let pick := fun (i : Fin u ⊕ Fin v) (j : Fin w ⊕ Fin z) => a (finSumFinEquiv i) (finSumFinEquiv j)
  ⟨fun i j => pick (.inl i) (.inl j), fun i j => pick (.inl i) (.inr j),
   fun i j => pick (.inr i) (.inl j), fun i j => pick (.inr i) (.inr j)⟩

theorem join_parts {u v w z α} (a : Grid (u+v) (w+z) α) :
    join (parts a).tl (parts a).tr (parts a).bl (parts a).br = a := by
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [join, parts, Matrix.submatrix, Matrix.fromBlocks]

theorem join_holds {u v w z} {a b c d} {A : Reals u w} {B : Reals u z} {C : Reals v w} {D : Reals v z}
    (ha : Encloses a A) (hb : Encloses b B) (hc : Encloses c C) (hd : Encloses d D) :
    Encloses (join a b c d) (join A B C D) := by
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j
  · simpa [join, Matrix.submatrix, Matrix.fromBlocks] using ha i j
  · simpa [join, Matrix.submatrix, Matrix.fromBlocks] using hb i j
  · simpa [join, Matrix.submatrix, Matrix.fromBlocks] using hc i j
  · simpa [join, Matrix.submatrix, Matrix.fromBlocks] using hd i j

theorem holds_parts {u v w z} {a : Boxes u w} {b : Boxes u z} {c : Boxes v w} {d : Boxes v z}
    {A : Reals (u+v) (w+z)} (h : Encloses (join a b c d) A) :
    Encloses a (parts A).tl ∧ Encloses b (parts A).tr ∧ Encloses c (parts A).bl ∧ Encloses d (parts A).br := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · simpa [join, parts, Matrix.submatrix, Matrix.fromBlocks] using h (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j))
  · simpa [join, parts, Matrix.submatrix, Matrix.fromBlocks] using h (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inr j))
  · simpa [join, parts, Matrix.submatrix, Matrix.fromBlocks] using h (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j))
  · simpa [join, parts, Matrix.submatrix, Matrix.fromBlocks] using h (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j))

theorem join_fill {u v w z} (a : Box) :
    join (fill (m:=u) (n:=w) a) (fill (n:=z) a) (fill (m:=v) a) (fill a) = fill a := by
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [join, fill, Matrix.submatrix, Matrix.fromBlocks]

theorem join_valid {u v w z} {a : Boxes u w} {b : Boxes u z} {c : Boxes v w} {d : Boxes v z}
    (ha : Valid a) (hb : Valid b) (hc : Valid c) (hd : Valid d) : Valid (join a b c d) := by
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [join, Matrix.submatrix, Matrix.fromBlocks] <;> first | apply ha | apply hb | apply hc | apply hd

abbrev Included {m n} (p s : Boxes m n) := ∀ (A : Reals m n), Encloses p A → Encloses s A
abbrev Prod {m n k} (p : Boxes m n) (q : Boxes n k) (s : Boxes m k) :=
  ∀ (A : Reals m n) (B : Reals n k), Encloses p A → Encloses q B → Encloses s (A*B)

theorem include_fill {m n} (a s : Box) (h : s.lo ≤ a.lo ∧ a.hi ≤ s.hi) : Included (fill (m:=m) (n:=n) a) (fill s) :=
  fun _ ha i j => ⟨(by exact_mod_cast h.1 : (s.lo:ℝ) ≤ a.lo).trans (ha i j).1,
    (ha i j).2.trans (by exact_mod_cast h.2)⟩

theorem mul_fill {m n k : ℕ} (a b t s : Box) (h : Box.MulOK a b t)
    (size : s.lo ≤ n*t.lo ∧ n*t.hi ≤ s.hi) : Prod (fill (m:=m) (n:=n) a) (fill (n:=k) b) (fill s) := by
  intro A B ha hb i j
  have ht u := Box.holds_mul (ha i u) (hb u j) h
  have hl := Finset.sum_le_sum (s:=Finset.univ) fun u _ => (ht u).1
  have hu := Finset.sum_le_sum (s:=Finset.univ) fun u _ => (ht u).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl hu
  exact ⟨(by exact_mod_cast size.1 : (s.lo:ℝ) ≤ n*(t.lo:ℝ)).trans hl,
    hu.trans (by exact_mod_cast size.2)⟩

def zeroBox : Box := ⟨0,0⟩
theorem zero_eq {m n} {A : Reals m n} (h : Encloses (fill zeroBox) A) : A = 0 := by
  ext i j
  exact le_antisymm (by simpa [fill, zeroBox] using (h i j).2) (by simpa [fill, zeroBox] using (h i j).1)
theorem holds_zero {m n} : Encloses (fill zeroBox) (0 : Reals m n) := fun _ _ => ⟨by simp [fill,zeroBox], by simp [fill,zeroBox]⟩
theorem mul_zero_left {m n k} (b : Boxes n k) : Prod (fill (m:=m) zeroBox) b (fill zeroBox) := by
  intro A B ha _
  rw [zero_eq ha, Matrix.zero_mul]
  exact holds_zero
theorem mul_zero_right {m n k} (a : Boxes m n) : Prod a (fill (n:=k) zeroBox) (fill zeroBox) := by
  intro A B _ hb
  rw [zero_eq hb, Matrix.mul_zero]
  exact holds_zero
abbrev EntryCert {m n} (f : ℝ → ℝ → ℝ) (p q s : Boxes m n) :=
  ∀ i j x y, (p i j).Holds x → (q i j).Holds y → (s i j).Holds (f x y)

theorem entry_join {u v w z} {f : ℝ → ℝ → ℝ} {a e r : Boxes u w} {b g s : Boxes u z}
    {c h t : Boxes v w} {d k l : Boxes v z}
    (ha : EntryCert f a e r) (hb : EntryCert f b g s) (hc : EntryCert f c h t) (hd : EntryCert f d k l) :
    EntryCert f (join a b c d) (join e g h k) (join r s t l) := by
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j
  · simpa [join, Matrix.submatrix, Matrix.fromBlocks] using ha i j
  · simpa [join, Matrix.submatrix, Matrix.fromBlocks] using hb i j
  · simpa [join, Matrix.submatrix, Matrix.fromBlocks] using hc i j
  · simpa [join, Matrix.submatrix, Matrix.fromBlocks] using hd i j

theorem entry_add {m n} (a b s : Box) (h : Box.AddOK a b s) :
    EntryCert (·+·) (fill (m:=m) (n:=n) a) (fill b) (fill s) :=
  fun _ _ _ _ hx hy => Box.holds_add hx hy h
theorem entry_sub {m n} (a b s : Box) (h : Box.SubOK a b s) :
    EntryCert (·-·) (fill (m:=m) (n:=n) a) (fill b) (fill s) :=
  fun _ _ _ _ hx hy => Box.holds_sub hx hy h
theorem entry_zero_left {m n} (a : Boxes m n) : EntryCert (·+·) (fill zeroBox) a a := by
  intro i j x y hx hy
  have hz : x = 0 := le_antisymm (by simpa [fill,zeroBox] using hx.2) (by simpa [fill,zeroBox] using hx.1)
  simpa [hz] using hy
theorem entry_zero_right {m n} (a : Boxes m n) : EntryCert (·+·) a (fill zeroBox) a :=
  fun i j x y hx hy => by simpa [add_comm] using entry_zero_left a i j y x hy hx

abbrev Madd {m n k p} (a : Boxes m n) (b : Boxes n p) (c : Boxes m k) (d : Boxes k p) (s : Boxes m p) :=
  ∀ A B C D, Encloses a A → Encloses b B → Encloses c C → Encloses d D → Encloses s (A*B+C*D)
theorem madd {m n k p} {a : Boxes m n} {b : Boxes n p} {c : Boxes m k} {d : Boxes k p} {x y s : Boxes m p}
    (hx : Prod a b x) (hy : Prod c d y) (hs : EntryCert (·+·) x y s) : Madd a b c d s :=
  fun A B C D ha hb hc hd i j => hs i j _ _ (hx A B ha hb i j) (hy C D hc hd i j)

theorem product_join {u v w z r s} {a : Boxes u w} {b : Boxes u z} {c : Boxes v w} {d : Boxes v z}
    {e : Boxes w r} {f : Boxes w s} {g : Boxes z r} {h : Boxes z s}
    {tl : Boxes u r} {tr : Boxes u s} {bl : Boxes v r} {br : Boxes v s}
    (p : Madd a e b g tl) (q : Madd a f b h tr) (t : Madd c e d g bl) (l : Madd c f d h br) :
    Prod (join a b c d) (join e f g h) (join tl tr bl br) := by
  intro A B ha hb
  obtain ⟨ha,hb',hc,hd⟩ := holds_parts ha
  obtain ⟨he,hf,hg,hh⟩ := holds_parts hb
  have result := join_holds (p _ _ _ _ ha he hb' hg) (q _ _ _ _ ha hf hb' hh)
    (t _ _ _ _ hc he hd hg) (l _ _ _ _ hc hf hd hh)
  let U := parts (u:=u) (v:=v) (w:=w) (z:=z) A
  let V := parts (u:=w) (v:=z) (w:=r) (z:=s) B
  have eqn : A * B = join (U.tl*V.tl+U.tr*V.bl) (U.tl*V.tr+U.tr*V.br)
      (U.bl*V.tl+U.br*V.bl) (U.bl*V.tr+U.br*V.br) := by
    conv_lhs => rw [← join_parts (u:=u) (v:=v) (w:=w) (z:=z) A,
      ← join_parts (u:=w) (v:=z) (w:=r) (z:=s) B]
    simp only [U, V, join, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  exact eqn.symm ▸ result

theorem incl_join {u v w z} {a e : Boxes u w} {b f : Boxes u z} {c g : Boxes v w} {d h : Boxes v z}
    (x : Included a e) (y : Included b f) (t : Included c g) (l : Included d h) :
    Included (join a b c d) (join e f g h) := by
  intro A ha
  obtain ⟨ha,hb,hc,hd⟩ := holds_parts ha
  rw [← join_parts (u:=u) (v:=v) (w:=w) (z:=z) A]
  exact join_holds (x _ ha) (y _ hb) (t _ hc) (l _ hd)

end Intval2Lean.Quad
