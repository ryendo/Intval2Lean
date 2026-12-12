import Intval2Lean.BinaryWord

namespace Intval2Lean.RadixProduct

def dot : List Int → List Int → Int
  | x::xs, y::ys => x*y + dot xs ys
  | _, _ => 0

end Intval2Lean.RadixProduct

namespace Intval2Lean.LiteralDot
open RadixProduct

/-- A cached arithmetic expression certified against the two original operand lists. -/
structure Checked (left right : List Int) where
  value : Int
  length_eq : left.length = right.length
  correct : dot left right = value

theorem dot_append (a b c d : List Int) (len : a.length = b.length) :
    dot (a ++ c) (b ++ d) = Int.add (dot a b) (dot c d) := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp_all [dot]
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have h : xs.length = ys.length := Nat.succ.inj len
      change x*y + dot (xs ++ c) (ys ++ d) = (x*y + dot xs ys) + dot c d
      rw [ih ys h, Int.add_assoc]
      rfl

theorem one (x y : Int) : dot [x] [y] = Int.mul x y := Int.add_zero _

theorem add (a b c d : List Int) (x y : Int) (len : a.length = b.length)
    (hx : dot a b = x) (hy : dot c d = y) :
    dot (a ++ c) (b ++ d) = Int.add x y := by
  rw [dot_append a b c d len, hx, hy]

/-- Combine separately checked blocks in their original order. -/
def Checked.join {a b c d} (l : Checked a b) (r : Checked c d) :
    Checked (a ++ c) (b ++ d) where
  value := Int.add l.value r.value
  length_eq := by simp [l.length_eq, r.length_eq]
  correct := add a b c d l.value r.value l.length_eq l.correct r.correct

/-- Restore the caller's input lists after checking literal scores once. -/
theorem Checked.bind {a b left right : List Int} {z : Int} (v : Checked a b)
    (ha : left = a) (hb : right = b) (hz : v.value = z) : dot left right = z := by
  rw [ha, hb, v.correct, hz]

open Lean Elab Term Meta

-- Prove the operand-list interpretation once. At a concrete leaf the two
-- signed integers are exactly the terms given by the user.
private inductive Operands where
  | empty
  | pair (left right : Int)
  | join (l r : Operands)

private def Operands.left : Operands → List Int
  | .empty => []
  | .pair x _ => [x]
  | .join l r => l.left ++ r.left

private def Operands.right : Operands → List Int
  | .empty => []
  | .pair _ y => [y]
  | .join l r => l.right ++ r.right

private def Operands.value : Operands → Int
  | .empty => 0
  | .pair x y => Int.mul x y
  | .join l r => Int.add l.value r.value

private theorem Operands.length_eq (t : Operands) : t.left.length = t.right.length := by
  induction t with
  | empty => rfl
  | pair => rfl
  | join _ _ l r => simp only [left, right, List.length_append, l, r]

private theorem Operands.correct (t : Operands) : dot t.left t.right = t.value := by
  induction t with
  | empty => rfl
  | pair x y => exact one x y
  | join l r hl hr => exact add _ _ _ _ _ _ l.length_eq hl hr

private partial def build (xs ys : Array Expr) (start stop : Nat) : Expr × Expr := Id.run do
  let len := stop-start
  if len == 0 then return (Lean.mkConst ``Operands.empty, mkIntLit 0)
  if len == 1 then
    let x := xs[start]!
    let y := ys[start]!
    return (mkApp2 (Lean.mkConst ``Operands.pair) x y, mkApp2 (Lean.mkConst ``Int.mul) x y)
  let mid := start + len / 2
  let (lt, lv) := build xs ys start mid
  let (rt, rv) := build xs ys mid stop
  return (mkApp2 (Lean.mkConst ``Operands.join) lt rt, mkApp2 (Lean.mkConst ``Int.add) lv rv)

/-- `literal_dot% [(a,b), (c,d)]` exhibits a balanced arithmetic expression and
a kernel proof that it is the dot product of exactly `[a,c]` and `[b,d]`.
Each input is an ordinary signed integer term and can reference a shared declaration. -/
elab "literal_dot% " "[" entries:term,* "]" : term => do
  let mut xs := #[]
  let mut ys := #[]
  for entry in entries.getElems do
    let `(($x:term, $y:term)) := entry | throwErrorAt entry "expected a pair of integer operands"
    xs := xs.push (← elabTermEnsuringType x (Lean.mkConst ``Int))
    ys := ys.push (← elabTermEnsuringType y (Lean.mkConst ``Int))
  let (tree, value) := build xs ys 0 xs.size
  let int := Lean.mkConst ``Int
  let left ← mkListLit int xs.toList
  let right ← mkListLit int ys.toList
  return mkAppN (Lean.mkConst ``Checked.mk)
    #[left, right, value, ← mkEqRefl (mkNatLit xs.size),
      mkApp (Lean.mkConst ``Operands.correct) tree]

end Intval2Lean.LiteralDot
