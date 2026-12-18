import Intval2Lean.Fused
import Intval2Lean.ZeroChannel
import Intval2Lean.HexWord

open Intval2Lean
#intval2lean_check Fused.source_eq
#intval2lean_check Fused.residues
#intval2lean_check Fused.value_eq
#intval2lean_check Fused.restore
#intval2lean_check ZeroChannel.zero_sound
#intval2lean_check ZeroChannel.product_eq
#intval2lean_check ZeroChannel.check_eq
#intval2lean_check ZeroChannel.restore
#print axioms Fused.source_eq
#print axioms Fused.value_eq
#print axioms Fused.restore
#print axioms ZeroChannel.zero_sound
#print axioms ZeroChannel.product_eq
#print axioms ZeroChannel.check_eq
#print axioms ZeroChannel.restore
