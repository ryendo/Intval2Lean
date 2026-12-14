import Intval2Lean.ConvolutionNatural

namespace Intval2Lean.ConvolutionKernel
open PackedInterval RadixProduct PackedSeparable ConvolutionEnclosure

noncomputable section

/-- Eliminate the list first, carrying the unconsumed coefficients as an argument. -/
def signed (step : ℕ) (bias : ℤ) (x : ℕ) (ys : List ℤ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun y _ next z => Int.add
      (Int.mul (Int.sub (Int.ofNat (Nat.mod z (Nat.shiftLeft 1 step))) bias) y)
      (next (Nat.shiftRight z step))) ys x

def natural (step x : ℕ) (ys : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun y _ next z => Nat.add (Nat.mul (Nat.mod z (Nat.shiftLeft 1 step)) y)
      (next (Nat.shiftRight z step))) ys x

theorem signed_eq (step bias x ys) :
    signed step bias x ys = ConvolutionInputs.evaluate step bias x ys := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih =>
    change ((↑(x % (1 <<< step)) : ℤ) - bias) * y + signed step bias (x >>> step) ys = _
    rw [ih,Nat.shiftLeft_eq,one_mul,ConvolutionInputs.evaluate]

theorem natural_eq (step x ys) :
    natural step x ys = ConvolutionNatural.evaluate step x ys := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih =>
    change x % (1 <<< step) * y + natural step (x >>> step) ys = _
    rw [ih,ConvolutionNatural.evaluate]

theorem identifySigned {G k p w a d} (cfg : ConvolutionCertificate.Constants G k p w a d)
    (b : Bank G k p d (2^w)) (t : Channel) (l : RightRow (G*k) a (2^w)) (x : ℕ) (z : ℤ)
    (hs : Int.beq' x (score t l + cfg.A*cfg.wholeOne) = true)
    (hz : Int.beq' (ConvolutionProduct.selected w k cfg.mask cfg.H cfg.outOne cfg.longOne
      (signed (w*k) (cfg.A*cfg.smallOne) x (b.words t).data)) z = true) :
    z = pack (((2:ℤ)^w)^k) (entry l b.blocks t) := by
  rw [Int.beq'_eq] at hs
  rw [Int.beq'_eq,signed_eq] at hz
  exact ConvolutionCertificate.identified cfg b t l x z hs hz

theorem identifyNatural {G k p w a d} (cfg : ConvolutionCertificate.Constants G k p w a d)
    (b : Bank G k p d (2^w)) (bn : ConvolutionNatural.Bank cfg b)
    (t : Channel) (l : RightRow (G*k) a (2^w)) (x : ℕ) (z : ℤ)
    (hs : Int.beq' x (score t l + cfg.A*cfg.wholeOne) = true)
    (hz : Int.beq' (ConvolutionNatural.selected w k cfg.mask cfg.H cfg.outOne (bn.correction t)
      (natural (w*k) x (bn.words t).data)) z = true) :
    z = pack (((2:ℤ)^w)^k) (entry l b.blocks t) := by
  rw [Int.beq'_eq] at hs
  rw [Int.beq'_eq,natural_eq] at hz
  exact ConvolutionNatural.identified cfg b bn t l x z hs hz

end
end Intval2Lean.ConvolutionKernel
