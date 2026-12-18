import Lean.Elab.Term

namespace Intval2Lean.HexWord
open Lean Elab Term

-- Lean's standard numeral reader multiplies the whole prefix by 16 for
-- every digit. Use it on short leaves, then concatenate balanced halves.
private partial def readHex (s : String) (start count : Nat) : Option Nat := do
  if count ≤ 512 then
    -- A leading one preserves zero digits and detects skipped separators.
    let v ← Syntax.decodeNatLitVal? ("0x1" ++ String.Pos.Raw.extract s ⟨start⟩ ⟨start+count⟩)
    let sentinel := 1 <<< (4*count)
    guard (sentinel ≤ v)
    return v - sentinel
  let mid := count / 2
  let high ← readHex s start mid
  let low ← readHex s (start+mid) (count-mid)
  return (high <<< (4*(count-mid))) + low

/-- The elaborated expression contains only a Nat literal. No proof or
unchecked arithmetic result is supplied by the elaborator. -/
elab "packed_nat% " x:num : term => do
  let s := x.raw[0].getAtomVal
  unless s.startsWith "0x" && s.utf8ByteSize > 2 do
    throwErrorAt x "expected a hexadecimal word without separators"
  let some n := readHex s 2 (s.utf8ByteSize - 2) | throwErrorAt x "invalid hexadecimal word"
  return mkRawNatLit n

end Intval2Lean.HexWord
