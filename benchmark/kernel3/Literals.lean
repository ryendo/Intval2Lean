import Case
import Lean

/- An independent post-build audit. The reference stream is assembled from the
   source by Python. This module supplies no proof to the checked product. -/
open Lean

private partial def little (d : ByteArray) (i count : Nat) : Nat :=
  if count == 1 then (d.extract i (i+8)).toUInt64LE!.toNat
  else
    let k := count / 2
    little d i k + (little d (i+8*k) (count-k) <<< (64*k))

private partial def numbers (e : Expr) : Array Nat :=
  if let .letE _ _ value body _ := e then numbers (body.instantiate1 value)
  else if let some n := e.rawNatLit? then #[n]
  else if e.isAppOf ``OfNat.ofNat then numbers e.getAppArgs[1]!
  else if e.isApp then e.getAppArgs.flatMap numbers
  else #[]

open Lean.Elab.Command in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? `Intval2Lean.Generated.Case_Study.result
    | throwError "missing theorem"
  let mut values : Std.HashMap String Expr := {}
  for name in env.header.moduleData[idx.toNat]!.constNames do
    let some ci := env.find? name | continue
    let some e := ci.value? true | continue
    let key := (privateToUserName name).toString
    values := values.insert key e
  let some file ← IO.getEnv "REFERENCE" | throwError "missing reference"
  let d ← IO.FS.readBinFile file
  let mut pos : Nat := 8
  let mut nw : Nat := 0
  let root := "Intval2Lean.Generated.Case_Study."
  for k in [:little d 0 1 + 2] do
    let tag := if k == 0 then "spreadSteps" else if k == 1 then "rightWords" else s!"entries{k-1}"
    let some e := values[root ++ "Coarse." ++ tag]? | throwError "missing {tag}"
    let ns := numbers e
    unless ns.size == little d pos 1 do throwError "length {tag} {ns.size}"
    pos := pos + 8
    for n in ns do
      let size := little d pos 1
      pos := pos + 8
      unless size > 0 && pos + 8*size ≤ d.size && n == little d pos size do
        throwError "word {nw} in {tag}"
      nw := nw + 1
      pos := pos + 8*size
  for letter in ["A","B","C"] do
    let some e := values[root ++ "gaps" ++ letter]? | throwError "missing gaps"
    let str ← IO.mkRef (#[] : Array String)
    e.forEach fun sub => do
      if let .lit (.strVal s) := sub then str.modify (·.push s)
    let size := little d pos 1
    pos := pos + 8
    let a ← str.get
    unless a.size == 1 && a[0]!.toUTF8 == d.extract pos (pos+size) do throwError "gaps {letter}"
    pos := pos+size
  unless pos == d.size do throwError "unconsumed input"
  logInfo m!"{nw} matched natural numbers and three gap strings"
