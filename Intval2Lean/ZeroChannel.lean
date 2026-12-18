import Intval2Lean.Fused

namespace Intval2Lean.ZeroChannel
open RadixProduct PackedInterval PackedSeparable ConvolutionEnclosure

/-- The strict digit bound rules out cancellation between signed positions. -/
def zero {n c base} (t : Channel) (l : RightRow n c base) : Bool :=
  decide (score t l = 0) && decide (2*c < base)

theorem zero_sound {n c base} (hb : 0 < base) (t : Channel) (l : RightRow n c base)
    (h : zero t l = true) (i : Fin n) : coeff t (l.atFin i) = 0 := by
  simp only [zero, Bool.and_eq_true, decide_eq_true_eq, score_eq] at h
  apply eq_of_pack_eq hb (fun j => coeff t (l.atFin j)) (fun _ => 0) _ _ i
  · intro j
    rw [sub_zero]
    exact (ConvolutionInputs.coeff_abs t _ (l.bounds j)).trans_lt h.2
  · simpa [pack] using h.1

variable {G k p w : ℕ} {a d : ℤ}
  (r : ConvolutionCertificate.Constants G k p w a d) (b : Bank G k p d (2^w))

/-- A zero transformed left row or an identically zero right channel makes
the entire output row vanish. Both decisions reduce on the actual inputs. -/
def product (l : RightRow (G*k) a (2^w)) (t : Channel) : ℤ :=
  if zero t l || b.blocks.data.all (zero (partner t)) then 0 else Fused.value r b true l t

theorem product_eq (l : RightRow (G*k) a (2^w)) (t : Channel) :
    product r b l t = Fused.value r b true l t := by
  unfold product
  split
  · rename_i h
    rw [Fused.value_eq]
    have h0 (j : Fin p) : entry l b.blocks t j = 0 := by
      unfold entry
      apply Finset.sum_eq_zero
      intro g _
      apply Finset.sum_eq_zero
      intro i _
      rcases Bool.or_eq_true_iff.mp h with hl | hr
      · rw [zero_sound (by positivity) _ _ hl,zero_mul]
      · have hh := List.all_eq_true.mp hr (b.blocks.atFin g) (List.get_mem ..)
        rw [zero_sound (by positivity) _ _ hh,mul_zero]
    simp [pack,h0]
  · rfl

variable {s : Config (G*k) p} {u : Config 0 (G*k)}
  (ea : Bulk.Layout u u.c) (ec : Bulk.Layout s s.c)
  (radix : ConvolutionCertificate.Constants G k p (u.w+1) u.c s.d)
  (tab : Bank G k p s.d u.base)

def check (x : Fused.Raw) : Bool :=
  if h : Fused.fits u x.1 = true ∧ Fused.fits s x.2 = true then
    let z := product radix tab (Fused.right ea x.1 h.1)
    let c := Fused.output ec x.2 h.2
    decide (Compare s (4*c.scores.1) (low z) ∧ Compare s (high z) (4*c.scores.2))
  else false

theorem check_eq (x : Fused.Raw) :
    check ea ec radix tab x = Fused.check ea ec radix tab true x := by
  have he (l) : product radix tab l = Fused.value radix tab true l := funext (product_eq radix tab l)
  simp only [check,Fused.check,he]

def restore (base : ((u.base)^k) = s.base) (x : Fused.Raw)
    (ok : check ea ec radix tab x = true) : Row s u.c tab.blocks :=
  Fused.restore ea ec radix tab true base x ((check_eq ea ec radix tab x).symm.trans ok)

end Intval2Lean.ZeroChannel
