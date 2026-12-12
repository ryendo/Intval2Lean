import Intval2Lean.LiteralDot
import Intval2Lean.Audit

namespace Intval2Lean.LiteralDot.Tests
open Intval2Lean.RadixProduct

-- The first bytes of this source are the ASCII bytes of `import Intval2Lean`.
example : (word_at% "LiteralDot.lean" 0 6 : Nat) = 0x696d706f7274 := rfl
example : (word_at% "LiteralDot.lean" 2 9 : Nat) = 0x706f727420496e7476 := rfl
example : (word_at% "LiteralDot.lean" 7 0 : Nat) = 0 := rfl
example : True := by
  fail_if_success
    let _ : Nat := word_at% "LiteralDot.lean" 1000000 2
  trivial

private def rightScore : Int := -17
private def left := [3, -2, 7]
private def right := [rightScore, 5, -4]
private def witness : Checked left right := literal_dot% [(3, rightScore), (-2, 5), (7, -4)]

theorem submitted : dot left right = -89 :=
  witness.bind rfl rfl (by decide +kernel)

private def emptyWitness : Checked [] [] := literal_dot% []
theorem appended : dot ([] ++ left) ([] ++ right) = -89 :=
  (emptyWitness.join witness).bind rfl rfl (by decide +kernel)

example : witness.value ≠ -90 := by decide +kernel
example (x s : Int) : dot [x,3] [s,rightScore] = Int.add (Int.mul x s) (Int.mul 3 rightScore) :=
  (literal_dot% [(x,s),(3,rightScore)]).correct

#intval2lean_check submitted
#intval2lean_check appended
end Intval2Lean.LiteralDot.Tests
