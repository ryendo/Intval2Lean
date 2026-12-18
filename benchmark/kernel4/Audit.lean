import Intval2Lean.ColumnDelta
import Intval2Lean.Alphabet
import Intval2Lean.ColumnMargin
import Intval2Lean.MomentProjection
import Intval2Lean.RowWords

open Intval2Lean

#intval2lean_check Alphabet.corners
#intval2lean_check Alphabet.exact_iff
#intval2lean_check Alphabet.lookup
#intval2lean_check Alphabet.certificate_iff
#intval2lean_check ColumnCover.valid
#intval2lean_check ColumnCover.lift
#intval2lean_check ColumnCover.enclosed
#intval2lean_check ColumnCover.margin
#intval2lean_check MomentProjection.vanish
#intval2lean_check MomentProjection.radix
#intval2lean_check MomentProjection.separated
#print axioms Alphabet.certificate_iff
#print axioms ColumnCover.enclosed
#print axioms ColumnCover.margin
#print axioms MomentProjection.radix
#print axioms MomentProjection.separated
#intval2lean_check ColumnDelta.steps_iff
#intval2lean_check ColumnDelta.certificate_iff
#print axioms ColumnDelta.certificate_iff
