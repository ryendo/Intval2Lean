import Case
import Lean.Util.ForEachExpr

open Lean in
run_cmd do
  let env ← getEnv
  let root := `Intval2Lean.Generated.Case_Study.result
  let some idx := env.getModuleIdxFor? root | throwError "missing result"
  let pending ← IO.mkRef [root]
  let visited ← IO.mkRef ({} : Std.HashSet Name)
  let allNodes ← IO.mkRef ({} : ExprSet)
  let proofs ← IO.mkRef ({} : ExprSet)
  let finalNodes ← IO.mkRef ({} : ExprSet)
  let mut theoremCount : Nat := 0
  repeat
    let n :: rest ← pending.get | break
    pending.set rest
    if (← visited.get).contains n then continue
    visited.modify (·.insert n)
    let some ci := env.find? n | throwError "missing {n}"
    let thm := match ci with | .thmInfo .. => true | _ => false
    if thm then theoremCount := theoremCount + 1
    let mut es := [(ci.type, false)]
    if let some v := ci.value? true then es := (v,true) :: es
    for (e, body) in es do
      e.forEach fun sub => do
        allNodes.modify (·.insert sub)
        if body && thm then proofs.modify (·.insert sub)
        if body && n == root then finalNodes.modify (·.insert sub)
        if let .const name _ := sub then
          if env.getModuleIdxFor? name == some idx then pending.modify (name :: ·)
  logInfo m!"decls={(← visited.get).size} theorems={theoremCount} all={(← allNodes.get).size} thmBodies={(← proofs.get).size} finalBody={(← finalNodes.get).size}"
