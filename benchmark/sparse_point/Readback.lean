import Lean

/- Read the numerals stored by Lean, without running the certificate's parser
   again. The separate Python audit checks the coordinates, scales, and both
   endpoints of every numerical entry. This utility generates no proof. -/
open Lean

private partial def clean (e : Expr) : Expr :=
  match e with
  | .letE _ _ v b _ => clean (b.instantiate1 v)
  | .mdata _ b => clean b
  | _ => e

private def unpack (e : Expr) (head : Name) (arity : Nat) : IO (Array Expr) := do
  let e := clean e
  unless e.isAppOfArity head arity do
    throw <| IO.userError s!"expected {head}/{arity}, found {e.getAppFn.constName?}/{e.getAppNumArgs}"
  return e.getAppArgs

private def number (e : Expr) : IO Nat := do
  let e := clean e
  let v := if e.isAppOfArity ``OfNat.ofNat 3 then e.getAppArgs[1]! else e
  let some n := v.rawNatLit? | throw <| IO.userError "expected a natural numeral"
  return n

private partial def items (l : Expr) : IO (List Expr) := do
  let l := clean l
  if l.isAppOfArity ``List.nil 1 then return []
  let a ← unpack l ``List.cons 3
  return a[1]! :: (← items a[2]!)

private def emit (tag : String) (i p step w v : Nat) : IO Unit := do
  let template := (2^w) * ((2^(step*p)-1) / (2^step-1) : Nat)
  let mut diff := v ^^^ template
  while diff != 0 do
    let j := diff.log2 / step
    let value := (v >>> (step*j)) % (2^step)
    unless j < p && value < 2^(w+1) do throw <| IO.userError "bad column or guard"
    IO.println s!"{tag} {i} {j} {Int.ofNat value - 2^w}"
    diff := diff % (2^(step*j))

private def readTerms (tag : String) (i n : Nat) (terms : Expr) : IO Unit := do
  for pair in (← items terms) do
    let fields ← unpack pair ``Prod.mk 4
    let z := clean fields[2]!
    let a ← if z.isAppOfArity ``Int.ofNat 1 then pure <| Int.ofNat (← number z.appArg!)
            else do
              let arg ← unpack z ``Int.negSucc 1
              pure <| Int.negSucc (← number arg[0]!)
    for idx in (← items fields[3]!) do
      let val ← unpack idx `Intval2Lean.SparsePoint.index 2
      let col ← number val[1]!
      unless (← number val[0]!)+1 == n && col < n do throw <| IO.userError "bad column"
      IO.println s!"{tag} {i} {col} {a}"

private partial def readBank (pairs : Bool) (n height : Nat) (e : Expr) (l u p t r : Nat) : IO Unit := do
  if u == l+1 then
    let args ← unpack e `Intval2Lean.SparsePoint.Bank.word 2
    if pairs then readTerms "B" l p args[1]!
    else
      let mut value ← number args[1]!
      let stride := (t+2)*p
      for k in [l*height:min n (u*height)] do
        emit "B" k p (t+2) r (value % (2^stride))
        value := value >>> stride
      unless value == 0 do throw <| IO.userError "excess bits in final block"
  else
    let args ← unpack e `Intval2Lean.SparsePoint.Bank.branch 4
    let k ← number args[1]!
    unless l < k && k < u do throw <| IO.userError "invalid bank split"
    readBank pairs n height args[2]! l k p t r
    readBank pairs n height args[3]! k u p t r

private def readRow (e : Expr) (i n p t : Nat) : IO Unit := do
  let args ← unpack e `Intval2Lean.SparsePoint.Row.mk 4
  unless (← number args[0]!) == n do throw <| IO.userError "wrong inner dimension"
  readTerms "A" i n args[1]!
  emit "L" i p (t+2) t (← number args[2]!)
  emit "U" i p (t+2) t (← number args[3]!)

private partial def readRows (env : NameMap Expr) (e : Expr) (start n p t : Nat) : IO Nat := do
  let e := clean e
  if let some name := e.constName? then
    let some value := env.find? name | throw <| IO.userError s!"unknown row group {name}"
    return ← readRows env value start n p t
  if e.isAppOfArity `Intval2Lean.PackedInterval.appendRows 5 then
    let args := e.getAppArgs
    let mid ← readRows env args[3]! start n p t
    return ← readRows env args[4]! mid n p t
  let data ← unpack e `Intval2Lean.RadixProduct.Rows.mk 4
  let mut i := start
  for row in (← items data[2]!) do
    readRow row i n p t
    i := i+1
  return i

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected Case.olean"
  let parts ← readModuleDataParts #[file]
  let some (mod, _) := parts[0]? | throw <| IO.userError "empty module"
  let mut defs : NameMap Expr := {}
  for c in mod.constants do
    if let .defnInfo d := c then defs := defs.insert d.name d.value
  let get (name : Name) : IO Expr := do
    let some e := defs.find? name | throw <| IO.userError s!"missing {name}"
    return clean e
  let inputA ← unpack (← get `Intval2Lean.Generated.Case_Study.inputA) `Intval2Lean.RadixProduct.model 4
  let inputB ← unpack (← get `Intval2Lean.Generated.Case_Study.inputB) `Intval2Lean.RadixProduct.model 4
  let output ← unpack (← get `Intval2Lean.Generated.Case_Study.output) `Intval2Lean.SparsePoint.boxes 7
  let m ← number inputA[0]!
  let n ← number inputA[1]!
  let p ← number inputB[1]!
  let da ← number inputA[3]!
  let db ← number inputB[3]!
  let a ← unpack inputA[2]! `Intval2Lean.SparsePoint.left 3
  let pairs := inputB[2]!.isAppOf `Intval2Lean.SparsePoint.Pairs.rhs
  let b ← if pairs then unpack inputB[2]! `Intval2Lean.SparsePoint.Pairs.rhs 3
          else unpack inputB[2]! `Intval2Lean.SparsePoint.rhs 4
  let bank ← if pairs then unpack b.back! `Intval2Lean.SparsePoint.Bank.row 3
             else unpack b.back! `Intval2Lean.SparsePoint.Bank.block 5
  let height ← if pairs then pure 1 else number bank[3]!
  unless height > 0 && (pairs || bank[2]! == output[3]!) do
    throw <| IO.userError "invalid height or block layout"
  unless (← number inputB[0]!) == n && (← number output[5]!) == da &&
      (← number output[6]!) == db && (pairs || output[3]! == b[2]!) &&
      output[4]! == a[2]! && (← number output[0]!) == m && (← number output[2]!) == p do
    throw <| IO.userError "inconsistent declarations"
  let layout ← unpack (← get output[3]!.constName!) `Intval2Lean.SparsePoint.Layout.mk 6
  let r ← number layout[1]!
  let t ← number layout[2]!
  IO.println s!"grid {m} {n} {p} {da} {db} {r} {t}"
  readBank pairs n height (← get bank.back!.constName!) 0 ((n+height-1)/height) p t r
  unless (← readRows defs a[2]! 0 n p t) == m do throw <| IO.userError "row count"
