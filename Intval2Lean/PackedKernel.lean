import Intval2Lean.PackedInterval

namespace Intval2Lean.PackedInterval.Kernel
open RadixProduct

noncomputable section

-- Keep the two sign-stable paths free of Decidable instances. In the crossing
-- case the first endpoint is negative and the second one is positive.
def upper (w : ℕ) (o t : ℤ) (x : Ends) (y : Ends × Ends) : ℤ :=
  Bool.rec
    (Bool.rec
      (Int.sub (laneMax w o (Int.add t (Int.mul x.1 y.1.1))
        (Int.add t (Int.mul x.2 y.1.2))) t)
      (Int.add (Int.mul x.1 y.2.1) (Int.mul x.2 (Int.sub y.1.1 y.2.1)))
      (Int.ble' x.2 0))
    (Int.add (Int.mul x.1 y.2.2) (Int.mul x.2 (Int.sub y.1.2 y.2.2)))
    (Int.ble' 0 x.1)

def dot (w : ℕ) (o t : ℤ) : List Ends → List (Ends × Ends) → Ends :=
  List.rec (fun _ => (0,0)) fun x _ next ys =>
    match ys with
    | [] => (0,0)
    | y :: tail =>
      let a := next tail
      (Int.sub a.1 (upper w o t (Int.neg x.2,Int.neg x.1) y),
       Int.add a.2 (upper w o t x y))

private theorem upper_eq (w : ℕ) (o t : ℤ) (x : Ends) (y : Ends × Ends) :
    upper w o t x y =
      if 0 ≤ x.1 then x.1*y.2.2 + x.2*(y.1.2-y.2.2)
      else if x.2 ≤ 0 then x.1*y.2.1 + x.2*(y.1.1-y.2.1)
      else laneMax w o (t+x.1*(if x.1 < 0 then y.1.1 else y.1.2))
        (t+x.2*(if x.2 < 0 then y.1.1 else y.1.2)) - t := by
  unfold upper
  cases h : Int.ble' 0 x.1 <;> simp only [Int.ble'_eq_false, Int.ble'_eq_true] at h
  · rw [if_neg h]
    cases e : Int.ble' x.2 0 <;> simp only [Int.ble'_eq_false, Int.ble'_eq_true] at e
    · rw [if_neg e, if_pos (by omega : x.1 < 0), if_neg (by omega : ¬x.2 < 0)]
      rfl
    · rw [if_pos e]; rfl
  · rw [if_pos h]; rfl

theorem dot_eq (w : ℕ) (o t : ℤ) (xs : List Ends) (ys : List (Ends × Ends)) :
    dot w o t xs ys = dotScores w o t xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      change (Int.sub (dot w o t xs ys).1 (upper w o t (Int.neg x.2,Int.neg x.1) y),
        Int.add (dot w o t xs ys).2 (upper w o t x y)) = _
      rw [ih,upper_eq,upper_eq]
      rfl

def check {n p} (s : Config n p) (l : List Ends) (r : List (Ends × Ends)) (z : Ends) : Bool :=
  let t := Int.mul s.M s.ones
  let a := dot s.w s.ones t l r
  Int.beq' (laneMax s.w s.ones (Int.add t z.1) (Int.add t a.1)) (Int.add t a.1) &&
  Int.beq' (laneMax s.w s.ones (Int.add t a.2) (Int.add t z.2)) (Int.add t z.2)

theorem check_iff {n p} (s : Config n p) l r z :
    check s l r z = true ↔ rowOK s l r z := by
  simp only [check,dot_eq,Bool.and_eq_true,Int.beq'_eq]
  rfl

def pair {n p} (s : Config n p) (r : Rows n (RightRow p s.d s.base))
    (a : InputRow n s.a) (c : ScoredRow p s.c s.base)
    (h : check s a.data (r.data.map RightRow.profile) c.scores = true) : CheckedRow s r :=
  ⟨a,c,(check_iff ..).mp h⟩

end
end Intval2Lean.PackedInterval.Kernel

namespace Intval2Lean.PackedInterval.Kernel

/-- Two adjacent streams of natural fields. The second contains widths.
No comparison of individual endpoints is required. -/
def expand (bits : ℕ) (offset : ℤ) : ℕ → ℕ → ℕ → List Ends
  | 0, _, _ => []
  | n+1, l, v =>
    let low := Int.sub (Int.ofNat (l % 2^bits)) offset
    (low, Int.add low (Int.ofNat (v % 2^bits))) ::
      expand bits offset n (l >>> bits) (v >>> bits)

theorem expand_length (bits offset n l v) : (expand bits offset n l v).length = n := by
  induction n generalizing l v with
  | zero => rfl
  | succ n ih => simp [expand,ih]

theorem expand_valid (bits : ℕ) (offset cap : ℤ) (lower : offset ≤ cap)
    (upper : 2*((2:ℤ)^bits-1)-offset ≤ cap) (n l v : ℕ) :
    (expand bits offset n l v).all
      (fun z => decide (-cap ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ cap)) = true := by
  induction n generalizing l v with
  | zero => rfl
  | succ n ih =>
    rw [expand,List.all_cons,Bool.and_eq_true]
    refine ⟨decide_eq_true ?_, ih ..⟩
    have bound (x : ℕ) : ((x % 2^bits : ℕ) : ℤ) < 2^bits := by
      exact_mod_cast Nat.mod_lt x (show 0 < 2^bits by positivity)
    have := bound l
    have := bound v
    change -cap ≤ (↑(l % 2^bits) : ℤ) - offset ∧
      (↑(l % 2^bits) : ℤ) - offset ≤ ↑(l % 2^bits) - offset + ↑(v % 2^bits) ∧
      (↑(l % 2^bits) : ℤ) - offset + ↑(v % 2^bits) ≤ cap
    omega

def input (n bits : ℕ) (offset cap : ℤ) (l v : ℕ)
    (room : offset ≤ cap ∧ 2*((2:ℤ)^bits-1)-offset ≤ cap)
    (_size : l < 2^(bits*n) ∧ v < 2^(bits*n)) : InputRow n cap :=
  ⟨⟨expand bits offset n l v, expand_length ..⟩, expand_valid _ _ _ room.1 room.2 ..⟩

end Intval2Lean.PackedInterval.Kernel
