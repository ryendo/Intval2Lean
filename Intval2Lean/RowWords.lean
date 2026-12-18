import Intval2Lean.HexWord
import Intval2Lean.Fused

namespace Intval2Lean.HexWord
open Lean Elab Term

/-- Read four literals per row in one elaborator call. Each pair still goes
through the supplied Lean decoder, including during independent replay. -/
elab "row_words% " a:term:max c:term:max "[" xs:num,* "]" : term => do
  let ty ← mkArrow (mkConst ``Nat) (mkConst ``Nat)
  let left ← elabTermEnsuringType a ty
  let out ← elabTermEnsuringType c ty
  let read (x : TSyntax `num) : TermElabM Expr := do
    let s := x.raw[0].getAtomVal
    unless s.startsWith "0x" && s.utf8ByteSize > 2 do throwErrorAt x "expected a hex word"
    let some n := readHex s 2 (s.utf8ByteSize - 2) | throwErrorAt x "invalid hex word"
    return mkRawNatLit n
  let data := xs.getElems
  unless data.size % 4 == 0 do throwError "expected four words per row"
  let pair (t x y : Expr) := mkApp4 (mkConst ``Prod.mk [0,0]) t t x y
  let field (f : Expr) (i : Nat) : TermElabM Expr := do
    return pair (mkConst ``Nat) (mkApp f (← read data[i]!)) (mkApp f (← read data[i+1]!))
  let mut rows := #[]
  for i in [:data.size:4] do
    rows := rows.push (pair (mkConst ``Fused.Pair) (← field left i) (← field out (i+2)))
  Meta.mkListLit (mkConst ``Fused.Raw) rows.toList

end Intval2Lean.HexWord
