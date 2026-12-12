import Intval2Lean.PackedSeparable
import Mathlib.Logic.Equiv.Fin.Basic

namespace Intval2Lean.ConvolutionInputs
open RadixProduct PackedInterval PackedSeparable

/-- Read one fixed-width group of coefficients per right-hand block. -/
def evaluate (step : ℕ) (blockBias : ℤ) (x : ℕ) : List ℤ → ℤ
  | [] => 0
  | y :: ys => ((x % 2^step : ℕ) - blockBias) * y +
      evaluate step blockBias (x >>> step) ys

def word {n} (b : ℕ) (x : Fin n → ℕ) : ℕ := ∑ i, x i*b^i.val

theorem word_succ {n} (b : ℕ) (x : Fin (n+1) → ℕ) :
    word b x = x 0 + b*word b (fun i => x i.succ) := by
  simp only [word,Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro i _; ring

theorem word_lt {n b : ℕ} (x : Fin n → ℕ) (_hb : 0 < b) (h : ∀ i, x i < b) :
    word b x < b^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word_succ,pow_succ']
    have a := ih (fun i => x i.succ) (fun i => h i.succ)
    have bnd := Nat.mul_le_mul_left b (show word b (fun i => x i.succ)+1 ≤ b^n by omega)
    rw [Nat.mul_succ] at bnd
    have := h 0
    omega

theorem evaluate_word {G} (step : ℕ) (bias : ℤ) (x : Fin G → ℕ) (y : Fin G → ℤ)
    (h : ∀ i, x i < 2^step) : evaluate step bias (word (2^step) x) (List.ofFn y) =
      ∑ i, ((x i:ℤ)-bias)*y i := by
  induction G with
  | zero => simp [evaluate]
  | succ G ih =>
    have pos : 0 < (2:ℕ)^step := by positivity
    rw [word_succ,List.ofFn_succ,Fin.sum_univ_succ,evaluate,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (h 0),Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt (h 0),Nat.zero_add,ih _ _ (fun i => h i.succ)]

theorem word_groups {G k} (b : ℕ) (x : Fin (G*k) → ℕ) :
    word (b^k) (fun g => word b (fun t : Fin k => x (finProdFinEquiv (g,t)))) =
      word b x := by
  unfold word
  rw [← finProdFinEquiv.sum_comp (fun i : Fin (G*k) => x i * b^i.val), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro g _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro t _
  simp [finProdFinEquiv_apply_val, pow_add,pow_mul,mul_assoc]

private theorem word_cast {n} (b : ℕ) (x : Fin n → ℕ) :
    (word b x : ℤ) = pack (b:ℤ) (fun i => (x i:ℤ)) := by simp [word,pack]

theorem coeff_abs {cap} (t : Channel) (x : Ends)
    (h : -cap ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ cap) : |coeff t x| ≤ 2*cap := by
  have h₁ := abs_le.mpr (And.intro h.1 (h.2.1.trans h.2.2))
  have h₂ := abs_le.mpr (And.intro (h.1.trans h.2.1) h.2.2)
  have := abs_nonneg x.1; have := abs_nonneg x.2
  cases t <;> simp only [coeff,SeparableProduct.zm,SeparableProduct.zd,
    SeparableProduct.ze,SeparableProduct.zr,abs_le] <;> omega

/-- The two large words computed externally are tied to all the exact left
endpoints by a single score equality and a geometric-series identity. -/
theorem evaluate_row {G k w cap} (a : RightRow (G*k) cap (2^(w:ℕ)))
    (t : Channel) (u : ℕ) (hu : 2*cap ≤ u) (room : (u:ℤ)+2*cap < (2:ℤ)^w)
    (source : ℕ) (wholeOne smallOne : ℤ)
    (hw : wholeOne = pack (2^w) (fun _ : Fin (G*k) => 1))
    (hs : smallOne = pack (2^w) (fun _ : Fin k => 1))
    (eq : (source:ℤ) = score t a + u*wholeOne) (y : Rows G ℤ) :
    evaluate (w*k) (u*smallOne) source y.data =
      ∑ g, pack (2^w) (fun t' : Fin k => coeff t (a.atFin (finProdFinEquiv (g,t')))) * y.atFin g := by
  let f (i : Fin (G*k)) := coeff t (a.atFin i)
  let shifted (i : Fin (G*k)) := (f i+u).toNat
  have bound i : |f i| ≤ 2*cap := coeff_abs t _ (a.bounds i)
  have cast i : (shifted i:ℤ) = f i+u := by
    have := (abs_le.mp (bound i)).1
    exact Int.toNat_of_nonneg (by omega)
  have fit i : shifted i < (2:ℕ)^w := by
    have h := (abs_le.mp (bound i)).2
    have : (shifted i:ℤ) < (2:ℤ)^w := by rw [cast]; omega
    exact_mod_cast this
  have digits : source = word (2^w) shifted := by
    apply Int.ofNat_inj.mp
    rw [word_cast,eq,score_eq,hw]
    push_cast
    simp only [cast]
    rw [pack_add]
    simp [f,pack,Finset.mul_sum]
  rw [digits,← word_groups,← y.collect,← pow_mul, evaluate_word]
  · apply Finset.sum_congr rfl; intro g _
    congr 1
    rw [word_cast,hs]
    push_cast
    simp only [cast,f,pack_add]
    simp [pack,Finset.mul_sum]
  · intro g
    rw [pow_mul]
    exact word_lt _ (by positivity) (fun t => fit (finProdFinEquiv (g,t)))

end Intval2Lean.ConvolutionInputs
