import Intval2Lean.LiteralDot

namespace Intval2Lean.LiteralDot
open Lean Elab Term

/-- Check the symbolic proof tree once for each commonly used block width.
    Every use then specializes one declaration to the exact signed operands. -/
macro "declare_dot_block " name:ident n:num : command => do
  let xs := (Array.range n.getNat).map fun i => mkIdent (.mkSimple s!"x{i}")
  let ys := (Array.range n.getNat).map fun i => mkIdent (.mkSimple s!"y{i}")
  let pairs ← (xs.zip ys).mapM fun (x,y) => `(($x, $y))
  let args := xs ++ ys
  `(def $name ($args:ident* : Int) := literal_dot% [$pairs,*])

declare_dot_block block2 2
declare_dot_block block4 4
declare_dot_block block8 8
declare_dot_block block16 16
declare_dot_block block32 32
declare_dot_block block64 64

private def intTerm (s : TSyntax `term) : TermElabM Expr := do
  if let some n := s.raw.isNatLit? then return mkIntLit (.ofNat n)
  if let `(-$n:num) := s then return mkIntLit (-(n.getNat : Int))
  elabTermEnsuringType s (Lean.mkConst ``Int)

/-- A precompiled balanced dot proof for literal pairs. Other widths use the
    general proof builder. Operands can reference previously checked data. -/
elab "block_dot% " "[" entries:term,* "]" : term => do
  let items := entries.getElems
  let block := match items.size with
    | 2 => some ``block2 | 4 => some ``block4 | 8 => some ``block8
    | 16 => some ``block16 | 32 => some ``block32 | 64 => some ``block64
    | _ => none
  if let some decl := block then
    let mut xs := #[]
    let mut ys := #[]
    for pair in items do
      let `(($x:term, $y:term)) := pair | throwErrorAt pair "expected a pair of integer operands"
      xs := xs.push (← intTerm x)
      ys := ys.push (← intTerm y)
    return mkAppN (Lean.mkConst decl) (xs ++ ys)
  elabTerm (← `(literal_dot% [$entries,*])) none

end Intval2Lean.LiteralDot
