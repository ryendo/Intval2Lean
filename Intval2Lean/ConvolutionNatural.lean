import Intval2Lean.ConvolutionCertificate
import Mathlib.Data.Int.ModEq

namespace Intval2Lean.ConvolutionNatural
open RadixProduct ConvolutionBlock ConvolutionInputs ConvolutionProduct

/-- Only the residue modulo `2^(w*p*k)` affects any selected output field.
    Natural representatives eliminate signed arithmetic at every inner node. -/
def evaluate (step : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | x, y::ys => (x % (1 <<< step)) * y + evaluate step (x >>> step) ys

/-- Select the natural result after applying the single bank-wide correction. -/
def selected (w k mask : ℕ) (guard ones : ℤ) (correction raw : ℕ) : ℤ :=
  ((((raw+correction) >>> (w*(k-1))) &&& mask : ℕ):ℤ) - guard*ones

private theorem evaluate_compat {G M : Nat} (step : ℕ) (bias : ℤ) (x : ℕ)
    (u : Fin G → ℕ) (v : Fin G → ℤ) (h : ∀ g, (u g:ℤ) ≡ v g [ZMOD (M:ℤ)]) :
    (evaluate step x (List.ofFn u) : ℤ) ≡
      ConvolutionInputs.evaluate step bias x (List.ofFn v) + bias*(List.ofFn v).sum [ZMOD (M:ℤ)] := by
  induction G generalizing x with
  | zero => simp [evaluate,ConvolutionInputs.evaluate]
  | succ G ih =>
    simp only [List.ofFn_succ,evaluate,ConvolutionInputs.evaluate,List.sum_cons,Nat.cast_add,Nat.cast_mul,
      Nat.one_shiftLeft]
    have a := (h 0).mul_left ((x%2^step:ℕ):ℤ)
    have b := ih (x >>> step) (fun g => u g.succ) (fun g => v g.succ) (fun g => h g.succ)
    convert a.add b using 1; ring

/-- The expensive dot product uses ordinary natural multiplication. Signed row
    and guard corrections are shared by all rows of a right bank. -/
theorem corrected_mod {G M : ℕ} (step : ℕ) (bias guardSum : ℤ) (x correction : ℕ)
    (u : Rows G ℕ) (v : Rows G ℤ) (h : ∀ g, (u.atFin g:ℤ) ≡ v.atFin g [ZMOD (M:ℤ)])
    (hc : (correction:ℤ) ≡ guardSum - bias*v.data.sum [ZMOD (M:ℤ)]) :
    ((evaluate step x u.data + correction : ℕ):ℤ) ≡
      ConvolutionInputs.evaluate step bias x v.data + guardSum [ZMOD (M:ℤ)] := by
  have e := evaluate_compat step bias x u.atFin v.atFin h
  rw [u.collect,v.collect] at e
  rw [Nat.cast_add]
  convert e.add hc using 1; ring

private theorem digit_modEq {b len x y : ℕ} (e : x ≡ y [MOD b^len]) (j : ℕ) (hj : j < len) :
    digit b x j = digit b y j := by
  have eq := e.of_dvd (pow_dvd_pow b (show j+1 ≤ len from hj))
  unfold digit
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,← pow_succ]
  exact congrArg (· / b^j) eq

/-- Replacing a guarded signed result by any congruent natural result leaves
    every selected output digit, and therefore the signed output score, unchanged. -/
theorem selected_congr {w k p mask x : ℕ} (hk : 0 < k) (guard ones : ℤ) (raw guardSum : ℤ)
    (nonneg : 0 ≤ raw + guardSum)
    (hm : mask = repeatDigit (((2:ℕ)^w)^k) (2^w-1) p)
    (he : (x:ℤ) ≡ raw + guardSum [ZMOD ((((2:ℕ)^w)^(p*k):ℕ):ℤ)]) :
    Int.ofNat ((x >>> (w*(k-1))) &&& mask) - guard*ones =
      Int.ofNat (((raw+guardSum).toNat >>> (w*(k-1))) &&& mask) - guard*ones := by
  have e : x ≡ (raw+guardSum).toNat [MOD (2^w)^(p*k)] := by
    apply Int.natCast_modEq_iff.mp; rwa [Int.toNat_of_nonneg nonneg]
  have ho : pack (((2:ℤ)^w)^k) (fun _ : Fin p => 1) = pack (((2:ℤ)^w)^k) (fun _ : Fin p => 1) := rfl
  let f (j : Fin p) : ℤ := (digit (2^w) (raw+guardSum).toNat (j.val*k+(k-1)) : ℕ)
  have orig := selected_score hk f 0 _ hm ho (z := (raw+guardSum).toNat) (fun j => by simp [f])
  have eq := selected_score hk f 0 _ hm ho (z := x) (fun j => by
    have lim := Nat.mul_le_mul_right k j.isLt; rw [Nat.succ_mul] at lim
    simp only [f,add_zero]; exact_mod_cast digit_modEq e _ (by omega : j.val*k+(k-1) < p*k))
  simp only [zero_mul,sub_zero] at orig eq
  exact congrArg (· - guard*ones) (eq.trans orig.symm)

/-- For a fixed right-hand bank, reuse the modular representatives of its
    block scores, and the additive correction, for every left-hand row. -/
structure Bank {G k p w a d} (cfg : ConvolutionCertificate.Constants G k p w a d)
    (b : ConvolutionEnclosure.Bank G k p d (2^w)) where
  words : PackedSeparable.Channel → Rows G ℕ
  correction : PackedSeparable.Channel → ℕ
  rightEq (t) (g : Fin G) : ((words t).atFin g : ℤ) ≡ (b.words t).atFin g [ZMOD ((2:ℤ)^w)^(p*k)]
  correctionEq (t) : (correction t:ℤ) ≡ cfg.H*cfg.longOne - (cfg.A*cfg.smallOne)*(b.words t).data.sum
    [ZMOD ((2:ℤ)^w)^(p*k)]

/-- A constructor for `Bank.rightEq` using rows of cached natural literals. -/
theorem right_of_map {G M : ℕ} (hm : 0 < M) (u : Rows G ℕ) (v : Rows G ℤ)
    (checked : u.data = v.data.map (fun z => (z % (M:ℤ)).toNat)) (g : Fin G) :
    (u.atFin g:ℤ) ≡ v.atFin g [ZMOD (M:ℤ)] := by
  rw [← u.collect,← v.collect,List.map_ofFn] at checked
  have e := congrFun (List.ofFn_inj.mp checked) g
  change u.atFin g = (v.atFin g % (M:ℤ)).toNat at e
  rw [e,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  exact Int.mod_modEq _ _

/-- Each right shard validates its natural representatives and signed sum once. -/
structure Group {G k p d base} (modulus : ℕ) (b : ConvolutionEnclosure.Bank G k p d base) where
  words : PackedSeparable.Channel → Rows G ℕ
  sums : PackedSeparable.Channel → ℤ
  checked t : (words t).data = (b.words t).data.map (fun z => (z % (modulus:ℤ)).toNat)
  summed t : (b.words t).data.sum = sums t

def Group.append {G J k p d base m} {b : ConvolutionEnclosure.Bank G k p d base}
    {c : ConvolutionEnclosure.Bank J k p d base} (x : Group m b) (y : Group m c) : Group m (b.append c) where
  words t := PackedInterval.appendRows (x.words t) (y.words t)
  sums t := x.sums t + y.sums t
  checked t := by simp [ConvolutionEnclosure.Bank.append,PackedInterval.appendRows,x.checked,y.checked]
  summed t := by simp [ConvolutionEnclosure.Bank.append,PackedInterval.appendRows,x.summed,y.summed]

/-- Assemble a bank after checking four shared modular corrections. -/
def Group.toBank {G k p w a d} (cfg : ConvolutionCertificate.Constants G k p w a d)
    {b : ConvolutionEnclosure.Bank G k p d (2^w)} (group : Group ((2^w)^(p*k)) b)
    (correction : PackedSeparable.Channel → ℕ)
    (h : ∀ t, (correction t:ℤ) = (cfg.H*cfg.longOne - (cfg.A*cfg.smallOne)*group.sums t) % (((2:ℤ)^w)^(p*k))) :
    Bank cfg b where
  words := group.words
  correction := correction
  rightEq t g := by simpa using right_of_map (M := (2^w)^(p*k)) (by positivity) _ _ (group.checked t) g
  correctionEq t := by rw [h,group.summed]; exact Int.mod_modEq _ _

/-- This closed value is the entire operation the kernel reduces for a row. -/
def tested {G k p w a d} {cfg : ConvolutionCertificate.Constants G k p w a d}
    {b : ConvolutionEnclosure.Bank G k p d (2^w)} (bn : Bank cfg b)
    (t : PackedSeparable.Channel) (source : ℕ) : ℤ :=
  selected w k cfg.mask cfg.H cfg.outOne (bn.correction t) (evaluate (w*k) source (bn.words t).data)

theorem identified {G k p w a d} (cfg : ConvolutionCertificate.Constants G k p w a d)
    (b : ConvolutionEnclosure.Bank G k p d (2^w)) (bn : Bank cfg b)
    (t : PackedSeparable.Channel) (l : PackedInterval.RightRow (G*k) a (2^w)) (source : ℕ) (z : ℤ)
    (hs : (source:ℤ) = PackedSeparable.score t l + cfg.A*cfg.wholeOne) (hz : tested bn t source = z) :
    z = pack (((2:ℤ)^w)^k) (ConvolutionEnclosure.entry l b.blocks t) := by
  apply ConvolutionCertificate.identified cfg b t l source z hs
  rw [← hz]
  let raw := ConvolutionInputs.evaluate (w*k) (cfg.A*cfg.smallOne) source (b.words t).data
  let x (g : Fin G) (i : Fin k) := PackedSeparable.coeff t (l.atFin (finProdFinEquiv (g,i)))
  let y (g : Fin G) (s : Fin (p*k)) := PackedSeparable.coeff (PackedSeparable.partner t) ((b.blocks.atFin g).atFin s)
  have eq : raw = ∑ g, signedWord (2^w) (x g)*signedWord (2^w) (y g) := by
    rw [show raw = _ from ConvolutionInputs.evaluate_row l t cfg.A cfg.left cfg.inputRoom source cfg.wholeOne
      cfg.smallOne cfg.whole_eq cfg.small_eq hs (b.words t)]
    apply Finset.sum_congr rfl; intro g _
    rw [b.word_at,PackedSeparable.score_eq]
    simp [signedWord,pack,x,y]
  have one : cfg.longOne = signedWord (2^w) (fun _ : Fin (k+p*k-1) => 1) := by
    simpa [signedWord,pack] using cfg.long_eq
  have nn : 0 ≤ raw + cfg.H*cfg.longOne := by
    rw [eq,one]
    apply guarded_nonnegative x y (A:=cfg.A) (B:=cfg.B) _ _ cfg.capacity
    · intro g i; exact (ConvolutionInputs.coeff_abs t _ (l.bounds _)).trans cfg.left
    · intro g s; exact (ConvolutionInputs.coeff_abs _ _ ((b.blocks.atFin g).bounds _)).trans cfg.right
  have modEq := corrected_mod (M:=(2^w)^(p*k)) (w*k) (cfg.A*cfg.smallOne) (cfg.H*cfg.longOne) source
    (bn.correction t) (bn.words t) (b.words t) (fun g => by simpa using bn.rightEq t g)
    (by simpa using bn.correctionEq t)
  exact (selected_congr cfg.nonempty cfg.H cfg.outOne raw (cfg.H*cfg.longOne) nn cfg.mask_eq modEq).symm

end Intval2Lean.ConvolutionNatural
