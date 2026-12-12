import Intval2Lean.ConvolutionProduct
import Intval2Lean.ConvolutionEnclosure

namespace Intval2Lean.ConvolutionCertificate
open PackedInterval RadixProduct PackedSeparable ConvolutionBlock ConvolutionProduct
open ConvolutionEnclosure (Bank)

theorem repunit {b z : ℤ} (n : ℕ) (hb : 1 < b) (h : (b-1)*z = b^n-1) :
    z = pack b (fun _ : Fin n => 1) := by
  rw [pack_list_eq,List.ofFn_const]
  exact (ChannelBounds.checked_ones n hb h).symm

structure Constants (G k p w : ℕ) (a d : ℤ) where
  A : ℕ
  B : ℕ
  H : ℕ
  mask : ℕ
  wholeOne : ℤ
  smallOne : ℤ
  outOne : ℤ
  longOne : ℤ
  nonempty : 0 < k
  left : 2*a ≤ A
  right : 2*d ≤ B
  inputRoom : (A:ℤ)+2*a < (2:ℤ)^w
  capacity : G*k*(A*B) ≤ H
  room : 2*H < 2^w
  mask_eq : mask = repeatDigit (((2:ℕ)^w)^k) (2^w-1) p
  whole_eq : wholeOne = pack ((2:ℤ)^w) (fun _ : Fin (G*k) => 1)
  small_eq : smallOne = pack ((2:ℤ)^w) (fun _ : Fin k => 1)
  out_eq : outOne = pack (((2:ℤ)^w)^k) (fun _ : Fin p => 1)
  long_eq : longOne = pack ((2:ℤ)^w) (fun _ : Fin (k+p*k-1) => 1)

/-- The selected integer is the complete output row of one signed
matrix product, packed at the coarser output radix. -/
def tested {G k p w a d} (cfg : Constants G k p w a d)
    (b : Bank G k p d (2^w)) (t : Channel) (source : ℕ) : ℤ :=
  selected w k cfg.mask cfg.H cfg.outOne cfg.longOne
    (ConvolutionInputs.evaluate (w*k) (cfg.A*cfg.smallOne) source (b.words t).data)

theorem identified {G k p w a d} (cfg : Constants G k p w a d)
    (b : Bank G k p d (2^w)) (t : Channel) (l : RightRow (G*k) a (2^w)) (source : ℕ) (z : ℤ)
    (hs : (source:ℤ) = score t l + cfg.A*cfg.wholeOne) (hz : tested cfg b t source = z) :
    z = pack (((2:ℤ)^w)^k) (ConvolutionEnclosure.entry l b.blocks t) := by
  rw [← hz]
  apply packed_row cfg.nonempty t l b.blocks cfg.left cfg.right cfg.capacity cfg.room _ cfg.outOne
          cfg.longOne _ cfg.mask_eq cfg.out_eq cfg.long_eq
  rw [ConvolutionInputs.evaluate_row l t cfg.A cfg.left cfg.inputRoom source cfg.wholeOne cfg.smallOne
        cfg.whole_eq cfg.small_eq hs]
  apply Finset.sum_congr rfl; intro g _
  rw [b.word_at]

end Intval2Lean.ConvolutionCertificate
