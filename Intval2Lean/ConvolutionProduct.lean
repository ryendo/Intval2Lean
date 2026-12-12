import Intval2Lean.SignedConvolution
import Intval2Lean.ConvolutionInputs
import Intval2Lean.ConvolutionMask

namespace Intval2Lean.ConvolutionProduct
open RadixProduct PackedInterval PackedSeparable ConvolutionBlock

/-- The right block lists each output column with its inner coefficients reversed. -/
def rightAt {G k p d b} (blocks : Rows G (RightRow (p*k) d b)) (g : Fin G) (t : Fin k) (j : Fin p) : Ends :=
  (blocks.atFin g).atFin (finProdFinEquiv (j,t.rev))

/-- The exact signed product for one of the four interval-product channels. -/
def rowValue {G k p ac bc b} (ch : Channel) (a : RightRow (G*k) ac b)
    (blocks : Rows G (RightRow (p*k) bc b)) (j : Fin p) : ℤ :=
  ∑ g, ∑ t : Fin k, coeff ch (a.atFin (finProdFinEquiv (g,t))) *
    coeff (partner ch) (rightAt blocks g t j)

/-- Select all output entries from a signed packed convolution in one operation. -/
def selected (w k mask : ℕ) (guard ones longOnes raw : ℤ) : ℤ :=
  ((((raw + guard*longOnes).toNat >>> (w*(k-1))) &&& mask : ℕ):ℤ) - guard*ones

/-- The selected packed result is the exact dot-product score on every column.
    The arithmetic certificate for `raw` refers to the same left and right
    endpoint data used in the resulting matrix statement. -/
theorem packed_row {G k p w A B H mask : ℕ} {ac bc : ℤ} (hk : 0 < k) (ch : Channel)
    (a : RightRow (G*k) ac (2^w)) (blocks : Rows G (RightRow (p*k) bc (2^w)))
    (ha : 2*ac ≤ (A:ℤ)) (hb : 2*bc ≤ (B:ℤ)) (capacity : G*k*(A*B) ≤ H) (room : 2*H < 2^w)
    (raw ones longOnes : ℤ)
    (eval_value : raw = ∑ g, pack (2^w) (fun t : Fin k => coeff ch (a.atFin (finProdFinEquiv (g,t)))) *
      score (partner ch) (blocks.atFin g))
    (hm : mask = repeatDigit (((2:ℕ)^w)^k) (2^w-1) p)
    (ho : ones = pack (((2:ℤ)^w)^k) (fun _ : Fin p => 1))
    (hl : longOnes = pack ((2:ℤ)^w) (fun _ : Fin (k+p*k-1) => 1)) :
    selected w k mask H ones longOnes raw = pack (((2:ℤ)^w)^k) (rowValue ch a blocks) := by
  let x (g : Fin G) (t : Fin k) := coeff ch (a.atFin (finProdFinEquiv (g,t)))
  let y (g : Fin G) (s : Fin (p*k)) := coeff (partner ch) ((blocks.atFin g).atFin s)
  have hx g t : |x g t| ≤ (A:ℤ) := (ConvolutionInputs.coeff_abs ch _ (a.bounds _)).trans ha
  have hy g s : |y g s| ≤ (B:ℤ) := (ConvolutionInputs.coeff_abs (partner ch) _ ((blocks.atFin g).bounds _)).trans hb
  unfold selected
  apply selected_score hk _ _ _ hm ho
  intro j
  have h := signedCentral hk x y hx hy capacity room j
  have split (g : Fin G) : score (partner ch) (blocks.atFin g) = signedWord (2^w) (y g) := by
    change _ = ∑ s, y g s * ((2^w : ℕ):ℤ)^s.val
    simp only [Nat.cast_pow,Nat.cast_ofNat]; exact score_eq _ _
  have cast {n} (v : Fin n → ℤ) : signedWord (2^w) v = pack ((2:ℤ)^w) v := by
    simp [signedWord,pack]
  rw [eval_value,hl]; simp only [split,←cast]
  rw [h,add_comm]
  congr 1
  unfold rowValue
  apply Finset.sum_congr rfl; intro g _
  apply Finset.sum_congr rfl; intro t _
  congr 1
  dsimp [rightAt,y]
  congr 2
  apply Fin.ext
  simp [finProdFinEquiv_apply_val,Fin.rev,Nat.mul_comm k j.val]; omega

end Intval2Lean.ConvolutionProduct
