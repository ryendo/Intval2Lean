import Intval2Lean.ConvolutionMask
import Lean.Elab.Term

/-!
# Exact sparse linear combinations of packed rows

A left row is a sum of multiples of indicator vectors. Grouping equal
coefficients is optional. The right rows and both submitted output endpoints
are packed in base 2^(t+2). The sign of *every* residual digit is checked by
one mask and one equality, using the row's absolute mass to exclude carries.
-/
namespace Intval2Lean.SparsePoint
open RadixProduct ConvolutionBlock
open PackedInterval (pack_add pack_sub pack_scale)

variable {m n p : ℕ}

abbrev Terms (n : ℕ) := List (ℤ × List (Fin n))

def gather (f : Fin n → ℤ) : List (Fin n) → ℤ
  | [] => 0
  | i :: is => f i + gather f is

def eval (f : Fin n → ℤ) : Terms n → ℤ
  | [] => 0
  | (a, is) :: xs => a * gather f is + eval f xs

def mass : Terms n → ℕ
  | [] => 0
  | (a, is) :: xs => a.natAbs * is.length + mass xs

/-- This interpretation includes omitted zeroes and adds duplicate indices.
    The proof does not rely on a uniqueness or nonzero assumption. -/
def coeff (xs : Terms n) (k : Fin n) : ℤ :=
  eval (fun i => if i = k then 1 else 0) xs

private theorem gather_basis (f : Fin n → ℤ) (is : List (Fin n)) :
    (∑ k, gather (fun i => if i = k then 1 else 0) is * f k) = gather f is := by
  induction is with
  | nil => simp [gather]
  | cons i is ih =>
    simp only [gather, add_mul, Finset.sum_add_distrib, ih]
    simp

theorem row_apply (xs : Terms n) (f : Fin n → ℤ) :
    (∑ k, coeff xs k * f k) = eval f xs := by
  unfold coeff
  induction xs with
  | nil => simp [eval]
  | cons x xs ih =>
    obtain ⟨a,is⟩ := x
    simp only [eval,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,ih,gather_basis]

private theorem gather_cap {f : Fin n → ℤ} {d : ℤ} (hf : ∀ k, |f k| ≤ d)
    (is : List (Fin n)) : |gather f is| ≤ is.length * d := by
  induction is with
  | nil => simp [gather]
  | cons i is ih =>
    rw [gather,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ d]
    exact (abs_add_le ..).trans (add_le_add (hf i) ih)

theorem eval_cap {f : Fin n → ℤ} {d : ℤ} (hf : ∀ k, |f k| ≤ d)
    (xs : Terms n) : |eval f xs| ≤ mass xs * d := by
  induction xs with
  | nil => simp [eval,mass]
  | cons x xs ih =>
    obtain ⟨a,is⟩ := x
    rw [eval,mass,Nat.cast_add,Nat.cast_mul,Int.natCast_natAbs,add_mul,mul_assoc]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (gather_cap hf is) (abs_nonneg a)) ih

theorem eval_pack (b : ℤ) (xs : Terms n) (f : Fin n → Fin p → ℤ) :
    eval (fun k => pack b (f k)) xs = pack b (fun j => eval (fun k => f k j) xs) := by
  simp only [← row_apply, pack, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The offset of a right entry is 2^r and that of an output entry is 2^t. -/
structure Layout (p : ℕ) where
  r : ℕ
  t : ℕ
  ones : ℕ
  fit : r ≤ t
  pattern : (2^(t+2)-1)*ones + 1 = (2^(t+2))^p

namespace Layout
variable (s : Layout p)
abbrev stride := s.t+2
abbrev base : ℤ := 2^s.stride
def mask (w : ℕ) : ℕ := (2^w-1)*s.ones

private theorem radix : 1 < (2:ℕ)^s.stride := by
  apply Nat.one_lt_two_pow
  simp [stride]

theorem mask_eq (w : ℕ) : s.mask w = repeatDigit (2^s.stride) (2^w-1) p := by
  apply repeat_checked s.radix
  unfold mask
  have h : (2^s.stride-1)*s.ones + 1 = (2^s.stride)^p := s.pattern
  rw [← h]
  ring

private theorem ones_eq : (s.ones : ℤ) = pack s.base (fun _ : Fin p => 1) := by
  have h : s.ones = repeatDigit (2^s.stride) 1 p :=
    repeat_checked s.radix (by rw [mul_one]; exact s.pattern)
  rw [h]
  unfold base
  suffices ∀ q, (repeatDigit (2^s.stride) 1 q : ℤ) =
      pack ((2:ℤ)^s.stride) (fun _ : Fin q => 1) from this p
  intro q
  induction q with
  | zero => simp [pack,repeatDigit]
  | succ q ih =>
    rw [repeatDigit,pack_succ,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ih]

def digitAt (w x : ℕ) (j : Fin p) : ℤ :=
  (((x >>> (s.stride*j.val)) % 2^(w+1) : ℕ):ℤ) - 2^w

def score (w x : ℕ) : ℤ :=
  Int.ofNat (x &&& s.mask (w+1)) - Int.ofNat (2^w * s.ones)

theorem score_eq (w x : ℕ) (fit : w ≤ s.t) :
    s.score w x = pack s.base (s.digitAt w x) := by
  have hx := repeat_and_pack s.stride (w+1) (by unfold stride; omega) x p
  unfold digitAt
  simp only [score, s.mask_eq, Int.ofNat_eq_natCast, hx, pack_sub]
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat, s.ones_eq, ← pack_scale]
  simp only [mul_one, base]

theorem digit_cap (w x : ℕ) (j : Fin p) : |s.digitAt w x j| ≤ (2:ℤ)^w := by
  have h : ((((x >>> (s.stride*j.val)) % 2^(w+1) : ℕ):ℤ)) < 2^(w+1) := by
    exact_mod_cast Nat.mod_lt _ (show 0 < 2^(w+1) by positivity)
  rw [pow_succ (2:ℤ)] at h
  rw [abs_le,digitAt]
  omega

noncomputable def unsigned (z : ℤ) : Bool := Int.beq' (Int.ofNat (z.toNat &&& s.mask (s.t+1))) z

/-- The mask alone could hide borrowing between digits. The strict digit
    bound implies that each signed digit equals its unsigned counterpart. -/
theorem nonneg (x : Fin p → ℤ) (hx : ∀ j, |x j| < 2^(s.t+1))
    (h : s.unsigned (pack s.base x) = true) (j : Fin p) : 0 ≤ x j := by
  let z := (pack s.base x).toNat
  let y (i : Fin p) : ℤ := ((z >>> (s.stride*i.val)) % 2^(s.t+1) : ℕ)
  have eq : pack s.base y = pack s.base x := by
    rw [unsigned,Int.beq'_eq,s.mask_eq] at h
    exact (repeat_and_pack _ _ (show s.t+1 ≤ s.stride by unfold stride; omega) z p).symm.trans h
  have hy (i : Fin p) : y i < 2^(s.t+1) := by
    unfold y
    exact_mod_cast Nat.mod_lt _ (show 0 < 2^(s.t+1) by positivity)
  have hs (i) : |y i - x i| < s.base := by
    have := abs_lt.mp (hx i)
    have := hy i
    have : 0 ≤ y i := by unfold y; positivity
    change _ < (2:ℤ)^(s.t+1+1)
    rw [pow_succ,abs_lt]
    omega
  rw [← eq_of_pack_eq (by unfold base; positivity) _ _ hs eq j]
  unfold y
  positivity

end Layout

/-- A balanced tree gives logarithmic access to the packed rows even
    under kernel reduction, where indexing an array can traverse its list. -/
inductive Bank (α : Type) where
  | word (data : α)
  | branch (split : ℕ) (low high : Bank α)

noncomputable def Bank.get {α : Type} (i : ℕ) : Bank α → α :=
  Bank.rec (fun x => x) (fun k _ _ l r => Bool.rec r l (Nat.blt i k))

noncomputable def Bank.row {α : Type} (b : Bank α) (i : Fin n) := b.get i.val

/-- Each leaf holds a block of rows. The score mask discards all bits
    above the selected row, so no remainder operation is needed here. -/
noncomputable def Bank.block (s : Layout p) (h : ℕ) (b : Bank ℕ) (i : Fin n) : ℕ :=
  b.get (i.val / h) >>> (s.stride*p*(i.val % h))

def geometric (stride p : ℕ) : ℕ := ((1 <<< (stride*p)) - 1) / ((1 <<< stride) - 1)

structure Row (n : ℕ) where
  terms : Terms n
  lo : ℕ
  hi : ℕ

/-- Use only after the literal reader has checked i < n+1. -/
def index (n i : ℕ) : Fin (n+1) := Fin.ofNat (n+1) i

namespace Literal
open Lean Elab Term

/- Only input data are elaborated. The expansions are lists of signed
   coefficients and indices, and ordinary kernel Nat literals. The reader
   never forms a product of two input matrices or synthesizes a bound. -/
private def readWord (p stride width : Nat) (data : TSyntax `str) : TermElabM Expr := do
  unless 0 < p && width < stride do throwErrorAt data "invalid sparse word dimensions"
  let bias := (1 : Nat) <<< width
  let mut z := Int.ofNat (bias * geometric stride p)
  let mut next := 0
  if !data.getString.isEmpty then
    for item in data.getString.splitOn " " do
      let [idx, val] := item.splitOn ":" | throwErrorAt data "expected column:integer"
      let some col := idx.toNat? | throwErrorAt data "invalid column"
      let some x := val.toInt? | throwErrorAt data "invalid signed integer"
      unless next ≤ col && col < p do throwErrorAt data "column repeated, out of order or out of range"
      unless x.natAbs < bias do throwErrorAt data "digit exceeds offset"
      z := z + x * Int.ofNat (1 <<< (stride * col))
      next := col + 1
  return mkRawNatLit z.toNat

private def readTerms (n : Nat) (data : TSyntax `str) : TermElabM Expr := do
  if n == 0 then throwErrorAt data "empty inner dimension"
  let fin := mkApp (mkConst ``Fin) (mkRawNatLit n)
  let indices := mkApp (mkConst ``List [.zero]) fin
  let pair := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Int) indices
  let mut groups := #[]
  let mut used := (0 : Nat)
  if !data.getString.isEmpty then
    for group in data.getString.splitOn " " do
      let [coeff, cols] := group.splitOn ":" | throwErrorAt data "expected integer:columns"
      let some a := coeff.toInt? | throwErrorAt data "invalid coefficient"
      let mut js := #[]
      for token in cols.splitOn "," do
        let some i := token.toNat? | throwErrorAt data "invalid column"
        unless i < n && !used.testBit i do throwErrorAt data "column repeated or out of range"
        used := used ||| (1 <<< i)
        js := js.push (mkApp2 (mkConst ``index) (mkRawNatLit (n-1)) (mkRawNatLit i))
      let z := match a with
        | .ofNat x => mkApp (mkConst ``Int.ofNat) (mkRawNatLit x)
        | .negSucc x => mkApp (mkConst ``Int.negSucc) (mkRawNatLit x)
      let ks ← Meta.mkListLit fin js.toList
      groups := groups.push (mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Int) indices z ks)
  Meta.mkListLit pair groups.toList

elab "sparse_terms% " n:num terms:str : term =>
  readTerms n.getNat terms

elab "sparse_word% " cols:num step:num offset:num data:str : term =>
  readWord cols.getNat step.getNat offset.getNat data

elab "sparse_row% " n:num p:num t:num terms:str l:str u:str : term => do
  let x ← readTerms n.getNat terms
  let low ← readWord p.getNat (t.getNat+2) t.getNat l
  let high ← readWord p.getNat (t.getNat+2) t.getNat u
  return mkApp4 (mkConst ``Row.mk) (mkRawNatLit n.getNat) x low high

end Literal

noncomputable section
variable (s : Layout p)

def check (contract : Terms n → ℤ) (x : Row n) : Bool :=
  let z := contract x.terms
  decide (mass x.terms * 2^s.r < 2^s.t) &&
    s.unsigned (z - s.score s.t x.lo) && s.unsigned (s.score s.t x.hi - z)

/-- Splitting a large check bounds the amount of kernel reduction retained
    at once. Concatenation keeps the original row order. -/
theorem check_append (test : Row n → Bool) {a d : ℕ} {u : Rows a (Row n)} {v : Rows d (Row n)}
    (leftOK : u.data.all test = true) (rightOK : v.data.all test = true) :
    (PackedInterval.appendRows u v).data.all test = true := by
  simp [PackedInterval.appendRows,leftOK,rightOK]

variable (B : Integers n p) (contract : Terms n → ℤ)
  (cap : ∀ k j, |B k j| ≤ (2:ℤ)^s.r)
  (correct : ∀ xs, contract xs = eval (fun k => pack s.base (B k)) xs)

include cap correct in
theorem checked (x : Row n) (ok : check s contract x = true) (j : Fin p) :
    s.digitAt s.t x.lo j ≤ ∑ k, coeff x.terms k * B k j ∧
      (∑ k, coeff x.terms k * B k j) ≤ s.digitAt s.t x.hi j := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, correct,
    s.score_eq _ _ (le_refl _), eval_pack s.base x.terms (fun k j => B k j), ← pack_sub] at ok
  obtain ⟨⟨hm,hl⟩,hu⟩ := ok
  have mass_lt : (mass x.terms:ℤ) * 2^s.r < 2^s.t := by exact_mod_cast hm
  let f (i : Fin p) := eval (fun k => B k i) x.terms
  have hf (i : Fin p) : |f i| < 2^s.t :=
    (eval_cap (fun k => cap k i) _).trans_lt mass_lt
  have hs (i) : |f i - s.digitAt s.t x.lo i| < 2^(s.t+1) := by
    rw [pow_succ]
    exact (abs_sub ..).trans_lt (by have := hf i; have := s.digit_cap s.t x.lo i; omega)
  have ht (i) : |s.digitAt s.t x.hi i - f i| < 2^(s.t+1) := by
    rw [pow_succ]
    exact (abs_sub ..).trans_lt (by have := hf i; have := s.digit_cap s.t x.hi i; omega)
  rw [row_apply x.terms (fun k => B k j)]
  exact ⟨sub_nonneg.mp (s.nonneg _ hs hl j), sub_nonneg.mp (s.nonneg _ ht hu j)⟩

def left (rows : Rows m (Row n)) : Integers m n := fun i => coeff (rows.atFin i).terms

def boxes (rows : Rows m (Row n)) (da db : ℕ) : Boxes m p := fun i j =>
  ⟨(s.digitAt s.t (rows.atFin i).lo j:ℚ) / (da*db : ℕ),
   (s.digitAt s.t (rows.atFin i).hi j:ℚ) / (da*db : ℕ)⟩

private theorem point_val {A : Integers m n} {d : ℕ} (X : Family (model A d)) (i j) :
    X.val i j = (A i j:ℝ)/d := by
  have h := X.property i j
  simpa [model] using le_antisymm h.2 h.1

theorem enclosed_of_rows (rows : Rows m (Row n)) (da db : ℕ)
    (ha : 0 < da) (hb : 0 < db)
    (bounds : ∀ x ∈ rows.data, ∀ j : Fin p,
      s.digitAt s.t x.lo j ≤ ∑ k, coeff x.terms k * B k j ∧
      (∑ k, coeff x.terms k * B k j) ≤ s.digitAt s.t x.hi j)
    (X : Family (model (left rows) da)) (Y : Family (model B db)) :
    Encloses (boxes s rows da db) (X.val * Y.val) := by
  intro i j
  have h := bounds (rows.atFin i) (List.get_mem ..) j
  have lo : (s.digitAt s.t (rows.atFin i).lo j : ℝ) ≤ ((left rows * B) i j : ℤ) := by
    rw [Matrix.mul_apply]; exact_mod_cast h.1
  have hi : (((left rows * B) i j : ℤ) : ℝ) ≤ s.digitAt s.t (rows.atFin i).hi j := by
    rw [Matrix.mul_apply]; exact_mod_cast h.2
  have eq : (X.val*Y.val) i j = (((left rows * B) i j : ℤ):ℝ) / (da*db) := by
    simp only [Matrix.mul_apply, point_val X, point_val Y, Int.cast_sum, Int.cast_mul,
      div_eq_mul_inv, Finset.sum_mul, mul_inv_rev]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [eq]
  simp only [boxes, Box.Holds]
  push_cast
  exact ⟨div_le_div_of_nonneg_right lo (by positivity), div_le_div_of_nonneg_right hi (by positivity)⟩

include cap correct in
theorem enclosed_by (rows : Rows m (Row n)) (da db : ℕ)
    (ha : 0 < da) (hb : 0 < db) (ok : rows.data.all (check s contract) = true)
    (X : Family (model (left rows) da)) (Y : Family (model B db)) :
    Encloses (boxes s rows da db) (X.val * Y.val) := by
  exact enclosed_of_rows s B rows da db ha hb
    (fun x hx => checked s B contract cap correct x (List.all_eq_true.mp ok _ hx)) X Y

section Packed
variable (b : Fin n → ℕ)

def rhs : Integers n p := fun k => s.digitAt s.r (b k)
def dot (xs : Terms n) : ℤ := eval (fun k => s.score s.r (b k)) xs

theorem enclosed (rows : Rows m (Row n)) (da db : ℕ)
    (ha : 0 < da) (hb : 0 < db) (ok : rows.data.all (check s (dot s b)) = true)
    (X : Family (model (left rows) da)) (Y : Family (model (rhs s b) db)) :
    Encloses (boxes s rows da db) (X.val * Y.val) :=
  enclosed_by s (rhs s b) (dot s b) (fun k j => s.digit_cap s.r (b k) j)
    (by intro xs; simp only [dot, s.score_eq _ _ s.fit, rhs]) rows da db ha hb ok X Y
end Packed

namespace Pairs

/-- A shift places the product in one column. An absent column contributes
    nothing, including when a whole row is missing. -/
def deposit (a : ℤ) : List (Fin p) → ℤ :=
  List.rec 0 fun j _ z => Int.add (a <<< (s.stride * j.val)) z

/-- Multiply a left coefficient by each distinct right coefficient once. -/
def times (a : ℤ) : Terms p → ℤ :=
  List.rec 0 fun y _ z => Int.add (deposit s (Int.mul a y.1) y.2) z

def dot (b : Fin n → Terms p) : Terms n → ℤ :=
  List.rec 0 fun x _ z => Int.add (gather (fun k => times s x.1 (b k)) x.2) z

private theorem deposit_eq (a : ℤ) (js : List (Fin p)) :
    deposit s a js = a * gather (fun j => s.base^j.val) js := by
  induction js with
  | nil => simp [deposit, gather]
  | cons j js ih =>
    change (a <<< (s.stride * j.val)) + deposit s a js = _
    rw [Int.shiftLeft_eq, ih, gather, mul_add, pow_mul]

theorem times_eq (a : ℤ) (ys : Terms p) :
    times s a ys = a * pack s.base (coeff ys) := by
  rw [pack, row_apply]
  induction ys with
  | nil => simp [times, eval]
  | cons y ys ih =>
    obtain ⟨b, js⟩ := y
    change deposit s (a*b) js + times s a ys = _
    rw [deposit_eq, ih, eval, mul_add, mul_assoc]

def rhs (b : Fin n → Terms p) : Integers n p := fun k => coeff (b k)

theorem dot_eq (b : Fin n → Terms p) (xs : Terms n) :
    dot s b xs = eval (fun k => pack s.base (rhs b k)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,is⟩ := x
    change gather (fun k => times s a (b k)) is + dot s b xs = _
    rw [ih, eval]
    congr 1
    induction is with
    | nil => simp [gather]
    | cons i is h => rw [gather,gather,h,times_eq,mul_add]; rfl

def bounded (d : ℕ) : Bank (Terms p) → Bool
  | .word ys => decide (mass ys ≤ d)
  | .branch _ l r => bounded d l && bounded d r

private theorem cap_of_bounded (d : ℕ) (tree : Bank (Terms p)) (ok : bounded d tree = true)
    (k : ℕ) : mass (tree.get k) ≤ d := by
  induction tree with
  | word ys => simpa [bounded,Bank.get] using ok
  | branch split l r ihl ihr =>
    simp only [bounded,Bool.and_eq_true] at ok
    change mass (Bool.rec (r.get k) (l.get k) (Nat.blt k split)) ≤ d
    cases Nat.blt k split
    · exact ihr ok.2
    · exact ihl ok.1

theorem enclosed (tree : Bank (Terms p)) (rows : Rows m (Row n)) (da db : ℕ)
    (ha : 0 < da) (hb : 0 < db) (bounds : bounded (2^s.r) tree = true)
    (ok : rows.data.all (check s (dot s tree.row)) = true)
    (X : Family (model (left rows) da)) (Y : Family (model (rhs (tree.row (n:=n))) db)) :
    Encloses (boxes s rows da db) (X.val * Y.val) := by
  refine enclosed_by s (rhs tree.row) (dot s tree.row) ?_ (dot_eq s _) rows da db ha hb ok X Y
  intro k j
  have h := eval_cap (f := fun i => if i = j then 1 else 0) (d := 1)
    (fun i => by split <;> simp) (tree.row k)
  rw [mul_one] at h
  exact h.trans (by exact_mod_cast cap_of_bounded _ tree bounds k.val)

end Pairs

section Equality

/-- Match rows in increasing order. Each chunk starts at an explicit offset. -/
def sameRows (test : ℕ → Row p → Bool) : ℕ → List (Row p) → Bool
  | _, [] => true
  | i, x :: xs => test i x && sameRows test (i+1) xs

variable (test : ℕ → Row p → Bool)

private theorem sameRows_append_list (start : ℕ) (xs ys : List (Row p))
    (a : sameRows test start xs = true)
    (b : sameRows test (start+xs.length) ys = true) :
    sameRows test start (xs ++ ys) = true := by
  induction xs generalizing start with
  | nil => exact b
  | cons x xs ih =>
    simp only [sameRows, Bool.and_eq_true] at a
    simp only [List.cons_append, sameRows, Bool.and_eq_true]
    refine ⟨a.1, ih (start+1) a.2 ?_⟩
    rw [List.length_cons, show start + (xs.length+1) = start+1+xs.length by omega] at b
    exact b

theorem sameRows_append (start : ℕ) {a d : ℕ} {u : Rows a (Row p)} {v : Rows d (Row p)}
    (l : sameRows test start u.data = true)
    (r : sameRows test (start+a) v.data = true) :
    sameRows test start (PackedInterval.appendRows u v).data = true :=
  sameRows_append_list test start u.data v.data l (by rw [u.size_eq]; exact r)

private theorem sameRows_at (start : ℕ) (xs : List (Row p))
    (ok : sameRows test start xs = true) (i : Fin xs.length) :
    test (start+i.val) (xs.get i) = true := by
  induction xs generalizing start with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    rw [sameRows,Bool.and_eq_true] at ok
    refine Fin.cases ?_ (fun k => ?_) i
    · exact ok.1
    · simp only [Fin.val_succ]
      rw [show start + (k.val+1) = start+1+k.val by omega]
      exact ih (start+1) ok.2 k

private theorem sameRows_apply {data : Rows p (Row p)}
    (ok : sameRows test 0 data.data = true) (i : Fin p) :
    test i.val (data.atFin i) = true := by
  have hh := sameRows_at test 0 data.data ok (i.cast data.size_eq.symm)
  simp only [Nat.zero_add, Fin.val_cast] at hh
  exact hh

/-- Row scores suffice for the two different encodings in a square
    certificate once both digit bounds have been proved. -/
def sameAt (h : ℕ) (tree : Bank ℕ) (i : ℕ) (x : Row p) : Bool :=
  let word := tree.get (i/h) >>> (s.stride*p*(i%h))
  decide (mass x.terms < 2^s.t) &&
    Int.beq' (Pairs.times s 1 x.terms) (s.score s.r word)

theorem equal_inputs {h : ℕ} {tree : Bank ℕ} {data : Rows p (Row p)} {d : ℕ}
    (ok : sameRows (sameAt s h tree) 0 data.data = true) :
    model (left data) d = model (rhs s (Bank.block s h tree) (n:=p)) d := by
  apply congrArg (fun M : Integers p p => model M d)
  ext i j
  have hh := sameRows_apply _ ok i
  simp only [sameAt,Bool.and_eq_true,decide_eq_true_eq,Int.beq'_eq,Pairs.times_eq,
    one_mul,s.score_eq _ _ s.fit] at hh
  obtain ⟨small,eq⟩ := hh
  refine eq_of_pack_eq (by unfold Layout.base; positivity) _ _ ?_ eq j
  intro k
  apply (abs_sub ..).trans_lt
  have ha := eval_cap (f := fun i => if i = k then 1 else 0) (d := 1)
    (fun i => by split <;> simp) (data.atFin i).terms
  rw [mul_one] at ha
  have hb : (mass (data.atFin i).terms:ℤ) < 2^s.t := by exact_mod_cast small
  have hc : (2:ℤ)^s.r ≤ 2^s.t := pow_le_pow_right₀ (by decide) s.fit
  have hd := s.digit_cap s.r (tree.get (i.val/h) >>> (s.stride*p*(i.val%h))) k
  change |eval _ (data.atFin i).terms| + _ < (2:ℤ)^(s.t+1+1)
  rw [pow_succ,pow_succ]
  omega

def Pairs.sameAt (tree : Bank (Terms p)) (i : ℕ) (x : Row p) : Bool :=
  x.terms == tree.get i

theorem Pairs.equal_inputs {tree : Bank (Terms p)} {data : Rows p (Row p)} {d : ℕ}
    (ok : sameRows (Pairs.sameAt tree) 0 data.data = true) :
    model (left data) d = model (Pairs.rhs (tree.row (n:=p))) d := by
  apply congrArg (fun M : Integers p p => model M d)
  ext i j
  have h := sameRows_apply _ ok i
  exact congrArg (fun xs => coeff xs j) (eq_of_beq h)
end Equality

end
end Intval2Lean.SparsePoint
