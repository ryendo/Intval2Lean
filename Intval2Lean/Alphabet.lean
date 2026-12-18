import Intval2Lean.Matrix

namespace Intval2Lean.Alphabet

/-- The exact product interval even when both factors straddle zero. -/
def hull (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

theorem corners (a b : Box) : Box.MulOK a b (hull a b) := by
  simp [Box.MulOK, Box.ContainsRat, hull]

private def Attains (a b : Box) (v : ℚ) : Prop :=
  ∃ x y : ℚ, a.ContainsRat x ∧ b.ContainsRat y ∧ x*y = v

private theorem choose {a b : Box} {x y : ℚ} (f : ℚ → ℚ → ℚ)
    (hf : ∀ u v, f u v = u ∨ f u v = v)
    (hx : Attains a b x) (hy : Attains a b y) : Attains a b (f x y) := by
  rcases hf x y with e | e
  · exact e.symm ▸ hx
  · exact e.symm ▸ hy

private theorem attained {a b : Box} (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    Attains a b (hull a b).lo ∧ Attains a b (hull a b).hi := by
  have ll : Attains a b (a.lo*b.lo) := ⟨_,_,⟨le_rfl,ha⟩,⟨le_rfl,hb⟩,rfl⟩
  have lh : Attains a b (a.lo*b.hi) := ⟨_,_,⟨le_rfl,ha⟩,⟨hb,le_rfl⟩,rfl⟩
  have hl : Attains a b (a.hi*b.lo) := ⟨_,_,⟨ha,le_rfl⟩,⟨le_rfl,hb⟩,rfl⟩
  have hh : Attains a b (a.hi*b.hi) := ⟨_,_,⟨ha,le_rfl⟩,⟨hb,le_rfl⟩,rfl⟩
  exact ⟨choose min min_choice (choose min min_choice ll lh) (choose min min_choice hl hh),
    choose max max_choice (choose max max_choice ll lh) (choose max max_choice hl hh)⟩

variable {m n p r : ℕ} {A : Boxes m n} {B : Boxes n p} {C : Boxes m p}

private theorem realizes (ha : Valid A) (hb : Valid B)
    (ok : ∀ X : Family A, ∀ Y : Family B, Encloses C (X.val * Y.val))
    (i : Fin m) (j : Fin p) (v : Fin n → ℚ)
    (hv : ∀ k, Attains (A i k) (B k j) (v k)) :
    (C i j).ContainsRat (∑ k, v k) := by
  choose x y h using hv
  let X : Reals m n := fun u k => if u = i then ↑(x k) else ↑(A u k).lo
  let Y : Reals n p := fun k u => if u = j then ↑(y k) else ↑(B k u).lo
  have hx : Encloses A X := by
    intro u k
    by_cases e : u = i
    · subst u
      simpa [X] using Box.holds_rat (h k).1
    simpa [X,e] using (Box.holds_rat (s:=A u k) (q:=(A u k).lo) ⟨le_rfl,ha u k⟩)
  have hy : Encloses B Y := by
    intro k u
    by_cases e : u = j
    · subst u
      simpa [Y] using Box.holds_rat (h k).2.1
    simpa [Y,e] using (Box.holds_rat (s:=B k u) (q:=(B k u).lo) ⟨le_rfl,hb k u⟩)
  have d : (X*Y) i j = ((∑ k, v k : ℚ) : ℝ) := by
    rw [Matrix.mul_apply, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [X,Y,← Rat.cast_mul,(h k).2.2]
  have z : (C i j).Holds ((X*Y) i j) := ok ⟨X,hx⟩ ⟨Y,hy⟩ i j
  rw [d] at z
  exact ⟨by exact_mod_cast z.1,by exact_mod_cast z.2⟩

/-- Necessity is entrywise. Distinct entries can use different extremizers. -/
theorem exact_iff (ha : Valid A) (hb : Valid B) :
    (∀ X : Family A, ∀ Y : Family B, Encloses C (X.val * Y.val)) ↔
    ∀ i j, (C i j).lo ≤ ∑ k, (hull (A i k) (B k j)).lo ∧
      (∑ k, (hull (A i k) (B k j)).hi) ≤ (C i j).hi := by
  constructor
  · intro ok i j
    exact ⟨(realizes ha hb ok i j _ (fun k => (attained (ha i k) (hb k j)).1)).1,
      (realizes ha hb ok i j _ (fun k => (attained (ha i k) (hb k j)).2)).2⟩
  · intro ok
    exact enclosed_mul (fun i j k => hull (A i k) (B k j)) (fun i j => ⟨fun _ => corners _ _,ok i j⟩)

/-- One ordinary product per right symbol and endpoint. -/
def table (side : Box → ℚ) (A : Boxes m n) (b : Box) : Rats m n :=
  fun i k => side (hull (A i k) b)

def mask (code : Matrix (Fin n) (Fin p) (Fin r)) (t : Fin r) : Rats n p :=
  fun k j => if code k j = t then 1 else 0

theorem lookup (side : Box → ℚ) (A : Boxes m n) (book : Fin r → Box)
    (code : Matrix (Fin n) (Fin p) (Fin r)) (i : Fin m) (j : Fin p) :
    (∑ t, (table side A (book t) * mask code t) i j) =
      ∑ k, side (hull (A i k) (book (code k j))) := by
  simp only [Matrix.mul_apply, table, mask, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- Complete reduction of a rectangular interval product to ordinary
matrix equalities plus two linear comparisons per output. -/
theorem certificate_iff (ha : Valid A) (hb : Valid B) (book : Fin r → Box)
    (code : Matrix (Fin n) (Fin p) (Fin r)) (decode : ∀ k j, B k j = book (code k j)) :
    (∀ X : Family A, ∀ Y : Family B, Encloses C (X.val * Y.val)) ↔
    ∃ L U : Fin r → Rats m p,
      (∀ t, table Box.lo A (book t) * mask code t = L t) ∧
      (∀ t, table Box.hi A (book t) * mask code t = U t) ∧
      ∀ i j, (C i j).lo ≤ ∑ t, L t i j ∧ (∑ t, U t i j) ≤ (C i j).hi := by
  rw [exact_iff ha hb]
  constructor
  · intro h
    refine ⟨_,_,fun _ => rfl,fun _ => rfl,?_⟩
    intro i j
    simpa only [lookup, decode] using h i j
  · rintro ⟨L,U,hL,hU,h⟩ i j
    simpa only [← hL, ← hU, lookup, decode] using h i j

end Intval2Lean.Alphabet
