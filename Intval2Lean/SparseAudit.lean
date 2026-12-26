import Intval2Lean.SparsePoint

/-!
# Match a square certificate against independent coordinate lists

The expected input and both expected endpoints are plain lists of column /
signed numerator pairs. Missing coordinates denote zero. No packing or
grouping is required of the client. These checks are additional to the
matrix-product proof and the proof identifying its two factors.
-/
namespace Intval2Lean.SparseAudit

open RadixProduct (Rows Integers pack eq_of_pack_eq model)
open SparsePoint

variable {n m : ℕ}
abbrev Line := List (ℕ × ℤ)

namespace Literal
open Lean Elab Term

/-- Read ordinary Lean numeral tokens. The expansion is an ungrouped list
    of (column, signed numerator) pairs. It performs no index arithmetic. -/
elab "sparse_line% " "[" items:term,* "]" : term => do
  let pair := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) (mkConst ``Int)
  let mut entries := #[]
  for item in items.getElems do
    let (j, a) ← match item with
      | `(($j:num, $z:num)) => pure (j.getNat, Int.ofNat z.getNat)
      | `(($j:num, - $z:num)) => pure (j.getNat, -Int.ofNat z.getNat)
      | _ => throwErrorAt item "expected a column and a signed integer"
    let z := match a with
      | .ofNat x => mkApp (mkConst ``Int.ofNat) (mkRawNatLit x)
      | .negSucc x => mkApp (mkConst ``Int.negSucc) (mkRawNatLit x)
    entries := entries.push (mkApp4 (mkConst ``Prod.mk [0,0]) (mkConst ``Nat)
      (mkConst ``Int) (mkRawNatLit j) z)
  Meta.mkListLit pair entries.toList

end Literal

def entry (j : ℕ) : Line → ℤ
  | [] => 0
  | (i,a) :: xs => (if i = j then a else 0) + entry j xs

/-- Columns must be in range and strictly increasing. -/
def ordered (n bound : ℕ) : ℕ → Line → Bool
  | _, [] => true
  | k, (i,a) :: xs => Nat.ble k i && Nat.blt i n &&
      Nat.ble a.natAbs bound && ordered n bound (i+1) xs

def word (stride : ℕ) : Line → ℤ
  | [] => 0
  | (i,a) :: xs => (a <<< (stride*i)) + word stride xs

private theorem before {k d : ℕ} {xs : Line} (ok : ordered n d k xs = true)
    {j : ℕ} (hj : j < k) : entry j xs = 0 := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    simp only [ordered, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ok
    rw [entry, if_neg (by omega : i ≠ j), ih ok.2 (by omega), zero_add]

private theorem cap {k d : ℕ} {xs : Line} (ok : ordered n d k xs = true)
    (j : ℕ) : |entry j xs| ≤ (d : ℤ) := by
  induction xs generalizing k with
  | nil => simp [entry]
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    simp only [ordered, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ok
    rw [entry]
    split
    · rw [before ok.2 (by omega), add_zero, abs_le]
      omega
    · rw [zero_add]
      exact ih ok.2

private theorem word_eq (s : Layout n) {k d : ℕ} {xs : Line} (ok : ordered n d k xs = true) :
    word s.stride xs = pack s.base (fun j : Fin n => entry j.val xs) := by
  induction xs generalizing k with
  | nil => simp [pack, word, entry]
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    simp only [ordered, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ok
    let col : Fin n := ⟨i,ok.1.1.2⟩
    have h (j : Fin n) : i = j.val ↔ col = j := by rw [Fin.ext_iff]
    rw [word, Int.shiftLeft_eq, pow_mul, ih ok.2]
    simp only [pack, entry, add_mul, Finset.sum_add_distrib, h, ite_mul, zero_mul]
    simp [Layout.base, col]

structure Expected where
  input : Line
  lower : Line
  upper : Line

def factor (e : Rows m Expected) (d : ℕ) : Boxes m n :=
  model (fun i j => entry j.val (e.atFin i).input) d

def result (e : Rows m Expected) (da db : ℕ) : Boxes m n := fun i j =>
  ⟨(entry j.val (e.atFin i).lower : ℚ) / (da*db : ℕ),
   (entry j.val (e.atFin i).upper : ℚ) / (da*db : ℕ)⟩

noncomputable section
variable (s : Layout n)

def matchesWord (xs : Line) (v : ℤ) : Bool :=
  ordered n (2^s.t) 0 xs && Int.beq' (word s.stride xs) v

private theorem matches_entry (xs : Line) (f : Fin n → ℤ)
    (hf : ∀ j, |f j| ≤ 2^s.t) (ok : matchesWord s xs (pack s.base f) = true) (j : Fin n) :
    f j = entry j.val xs := by
  rw [matchesWord, Bool.and_eq_true, Int.beq'_eq] at ok
  have eq := (word_eq s ok.1).symm.trans ok.2
  refine (eq_of_pack_eq (by unfold Layout.base; positivity) _ _ ?_ eq j).symm
  intro i
  apply (abs_sub ..).trans_lt
  have h := cap ok.1 i.val
  push_cast at h
  change _ < (2:ℤ)^(s.t+1+1)
  rw [pow_succ, pow_succ]
  have := hf i
  have : (0:ℤ) < 2^s.t := by positivity
  omega

def checkPair (pair : Row n × Expected) : Bool :=
  let x := pair.1
  let e := pair.2
  decide (mass x.terms < 2^s.t) &&
    matchesWord s e.input (Pairs.times s 1 x.terms) &&
    matchesWord s e.lower (s.score s.t x.lo) &&
    matchesWord s e.upper (s.score s.t x.hi)

def agree (xs : Rows m (Row n)) (ys : Rows m Expected) : Bool :=
  (xs.data.zip ys.data).all (checkPair s)

theorem agree_append {a b : ℕ} {l : Rows a (Row n)} {r : Rows b (Row n)}
    {u : Rows a Expected} {v : Rows b Expected}
    (hl : agree s l u = true) (hr : agree s r v = true) :
    agree s (PackedInterval.appendRows l r) (PackedInterval.appendRows u v) = true := by
  unfold agree at *
  simp only [PackedInterval.appendRows, List.zip_append (l.size_eq.trans u.size_eq.symm),
    List.all_append, hl, hr, Bool.and_true]

private theorem row_eq {x : Row n} {e : Expected}
    (ok : checkPair s (x,e) = true) (j : Fin n) :
    coeff x.terms j = entry j.val e.input ∧
    s.digitAt s.t x.lo j = entry j.val e.lower ∧
    s.digitAt s.t x.hi j = entry j.val e.upper := by
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq, Pairs.times_eq, one_mul,
    s.score_eq _ _ (le_refl _)] at ok
  obtain ⟨⟨⟨small,ha⟩,hl⟩,hu⟩ := ok
  refine ⟨matches_entry s _ _ ?_ ha j, matches_entry s _ _ (s.digit_cap _ _) hl j,
    matches_entry s _ _ (s.digit_cap _ _) hu j⟩
  intro i
  have h := eval_cap (f := fun k => if k = i then 1 else 0) (d := 1)
    (fun k => by split <;> simp) x.terms
  rw [mul_one] at h
  exact h.trans (by exact_mod_cast small.le)

/-- The optional audit checks all coordinates, including every implicit zero. -/
theorem bind {rows : Rows m (Row n)} {ref : Rows m Expected} (da db : ℕ)
    (ok : agree s rows ref = true) :
    model (left rows) da = (factor ref da : Boxes m n) ∧
      boxes s rows da db = (result ref da db : Boxes m n) := by
  have atRow (i : Fin m) : checkPair s (rows.atFin i, ref.atFin i) = true := by
    have h : i.val < (rows.data.zip ref.data).length := by
      simp [rows.size_eq, ref.size_eq]
    have hh := List.all_eq_true.mp ok _ (List.getElem_mem h)
    rw [List.getElem_zip] at hh
    exact hh
  constructor
  · apply congrArg (fun M : Integers m n => model M da)
    ext i j
    exact (row_eq s (atRow i) j).1
  · funext i j
    obtain ⟨_,hl,hu⟩ := row_eq s (atRow i) j
    simp only [boxes, result, hl, hu]

end
end Intval2Lean.SparseAudit
