import Intval2Lean.PackedSeparable

namespace Intval2Lean.PackedSeparable
open RadixProduct PackedInterval

/-- Keep the value as a short kernel computation on the submitted data. The
    same RHS block can serve all output rows without serializing its entries
    or the transformed left endpoint list again. -/
def compactBlock {n c} (f : Ends → ℤ) (x : InputRow n c) (r : List ℤ) (h : r.length = n) :
    LiteralDot.Checked (x.data.map f) r where
  value := dot (x.data.map f) r
  length_eq := by rw [List.length_map,x.size_eq,h]
  correct := rfl

end Intval2Lean.PackedSeparable
