import Lean.CoreM
import Lean.Replay

/-!
Measure repeated kernel replay from one fixed set of imports. Each input is
a locally built flat Case.olean, with the same import list. No declarations
from a preceding case are inserted into the shared starting environment.
This is a benchmark for trusted local files, not a loader for arbitrary oleans.
-/

open Lean
private def resultName := `Intval2Lean.Generated.Case_Study.result
private def squareName := `Intval2Lean.Generated.Case_Study.square

/-- Traverse the actual kernel declarations, retaining visited names only
    for the immutable imports. The normal build also runs Lean's own
    #print axioms and Intval2Lean's audit on both theorems. -/
private def audit (env : Kernel.Environment) (old : NameSet) : IO NameSet := do
  for name in [resultName, squareName] do
    let some (.thmInfo _) := env.find? name
      | throw <| IO.userError s!"missing theorem {name}"
  let mut seen := old
  let mut todo := [resultName, squareName]
  while let name :: rest := todo do
    todo := rest
    if seen.contains name then continue
    let some c := env.find? name | throw <| IO.userError s!"missing declaration {name}"
    if c.isAxiom && ![``propext, ``Classical.choice, ``Quot.sound].contains name then
      throw <| IO.userError s!"unexpected axiom {name}"
    seen := seen.insert name
    for n in c.getUsedConstantsAsSet do
      todo := n :: todo
  return seen

private def replay (env : Environment) (data : ModuleData) (seen : NameSet) : IO NameSet := do
  unless data.constants.size == data.constNames.size do
    throw <| IO.userError "unequal declaration counts"
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for n in data.constNames, c in data.constants do
    unless c.name == n && !constants.contains n && (env.toKernelEnv.find? n).isNone do
      throw <| IO.userError s!"invalid or duplicate declaration {n}"
    if c.isUnsafe || c.isPartial || c.isAxiom then
      throw <| IO.userError s!"unsupported declaration {n}"
    constants := constants.insert n c
  unless constants.contains resultName && constants.contains squareName do
    throw <| IO.userError "missing result or square"
  let checked ← env.replay constants
  let checkedNames ← audit checked.toKernelEnv seen
  -- No names from this case can influence any subsequent audit.
  return data.constNames.foldl (fun acc name => acc.erase name) checkedNames

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw <| IO.userError "pass one or more local Case.olean files"
  initSearchPath (← findSysroot)
  let mut base : Option (Array Import × Environment) := none
  let mut visited : NameSet := {}
  for name in paths do
    let start ← IO.monoNanosNow
    let path : System.FilePath := name
    if (← (OLeanLevel.server.adjustFileName path).pathExists) ||
        (← (OLeanLevel.private.adjustFileName path).pathExists) then
      throw <| IO.userError "expected a flat .olean without sidecars"
    let (data, _) ← readModuleData path
    if data.isModule then throw <| IO.userError "expected a flat certificate"
    let imported ← IO.monoNanosNow
    let (imports, env) ← match base with
      | some pair => pure pair
      | none => do
        let (_, state) ← importModulesCore data.imports |>.run
        let env ← finalizeImport state data.imports {} 0 false false (isModule := true)
        pure (data.imports, env)
    unless data.imports == imports do throw <| IO.userError "mismatched imports"
    let after ← IO.monoNanosNow
    let cost := if base.isSome then 0 else after-imported
    base := some (imports, env)
    visited ← replay env data visited
    let elapsed := (← IO.monoNanosNow) - start
    IO.println s!"ok\t{name}\t{cost}\t{elapsed-cost}"
