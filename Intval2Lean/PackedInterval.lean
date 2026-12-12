import Intval2Lean.RadixRows
import Mathlib.Data.Nat.Bitwise

namespace Intval2Lean.PackedInterval
open RadixProduct

theorem pack_add {p} (b : ℤ) (x y : Fin p → ℤ) :
    pack b (fun j => x j + y j) = pack b x + pack b y := by
  simp [pack,add_mul,Finset.sum_add_distrib]

theorem pack_sub {p} (b : ℤ) (x y : Fin p → ℤ) :
    pack b (fun j => x j - y j) = pack b x - pack b y := by
  simp [pack,sub_mul,Finset.sum_sub_distrib]

theorem pack_scale {p} (b c : ℤ) (x : Fin p → ℤ) :
    pack b (fun j => c * x j) = c * pack b x := by
  simp [pack,Finset.mul_sum,mul_assoc]

private theorem pack_nat {p} (b : ℕ) (x : Fin p → ℕ) :
    0 ≤ pack (b:ℤ) (fun j => (x j : ℤ)) := by
  apply Finset.sum_nonneg; intro j _; positivity

private theorem and_cons {w a c : ℕ} (x y : ℕ) (ha : a < 2^w) (hc : c < 2^w) :
    (a + 2^w*x) &&& (c + 2^w*y) = (a &&& c) + 2^w*(x &&& y) := by
  let z := (a + 2^w*x) &&& (c + 2^w*y)
  have low : z % 2^w = a &&& c := by
    simp [z,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc]
  have high : z / 2^w = x &&& y := by
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib]
    simp [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left, Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hc]
  rw [← low,← high,Nat.mod_add_div]

private def band (x y : ℤ) : ℤ := (x.toNat &&& y.toNat : ℕ)

theorem pack_and_nat {p} (w : ℕ) (x y : Fin p → ℕ)
    (hx : ∀ j, x j < 2^w) (hy : ∀ j, y j < 2^w) :
    band (pack (2^w) (fun j => (x j:ℤ))) (pack (2^w) (fun j => (y j:ℤ))) =
      pack (2^w) (fun j => ((x j &&& y j : ℕ):ℤ)) := by
  induction p with
  | zero => simp [pack,band]
  | succ p ih =>
    rw [pack_succ,pack_succ,pack_succ]
    have xx := pack_nat (2^w) (fun j : Fin p => x j.succ)
    have yy := pack_nat (2^w) (fun j : Fin p => y j.succ)
    push_cast at xx yy
    unfold band
    rw [Int.toNat_add (by positivity) (by positivity), Int.toNat_add (by positivity) (by positivity)]
    have hb : 0 ≤ (2:ℤ)^w := by positivity
    simp only [Int.toNat_natCast,Int.toNat_mul hb xx,
      Int.toNat_mul hb yy, Int.toNat_pow_of_nonneg (by decide : (0:ℤ) ≤ 2), show (2:ℤ).toNat = 2 from rfl]
    rw [and_cons _ _ (hx 0) (hy 0)]
    push_cast
    rw [← ih (fun j => x j.succ) (fun j => y j.succ) (fun j => hx _) (fun j => hy _)]
    rfl

private theorem pack_and {p} (w : ℕ) (x y : Fin p → ℤ)
    (hx : ∀ j, 0 ≤ x j ∧ x j < 2^w) (hy : ∀ j, 0 ≤ y j ∧ y j < 2^w) :
    band (pack (2^w) x) (pack (2^w) y) = pack (2^w) (fun j => band (x j) (y j)) := by
  have h := pack_and_nat w (fun j => (x j).toNat) (fun j => (y j).toNat)
    (fun j => by exact_mod_cast (show ((x j).toNat:ℤ) < (2:ℤ)^w by simpa [(hx j).1] using (hx j).2))
    (fun j => by exact_mod_cast (show ((y j).toNat:ℤ) < (2:ℤ)^w by simpa [(hy j).1] using (hy j).2))
  change _ = pack _ (fun j => (( (x j).toNat &&& (y j).toNat : ℕ):ℤ))
  simpa only [Int.toNat_of_nonneg (hx _).1, Int.toNat_of_nonneg (hy _).1] using h

private theorem guard_bit (w : ℕ) (z : ℤ) (hz : 0 ≤ z) (h : z < 2*(2:ℤ)^w) :
    band z (2^w) = if (2:ℤ)^w ≤ z then 2^w else 0 := by
  let g := (2:ℕ)^w
  have hg : 0 < g := by dsimp [g]; positivity
  have hz' : z.toNat < 2*g := by exact_mod_cast (show (z.toNat:ℤ) < 2*(2:ℤ)^w by simpa [hz] using h)
  have hnat : ((2:ℤ)^w).toNat = g := by simp [g, Int.toNat_pow_of_nonneg]
  unfold band
  rw [hnat, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  by_cases big : (2:ℤ)^w ≤ z
  · have ge : g ≤ z.toNat := by exact_mod_cast (show (2:ℤ)^w ≤ (z.toNat:ℤ) by simpa [hz] using big)
    have h1 : 1 ≤ z.toNat / g := (Nat.le_div_iff_mul_le hg).2 (by simpa using ge)
    have h2 : z.toNat / g < 2 := (Nat.div_lt_iff_lt_mul hg).2 hz'
    have hd : z.toNat / g = 1 := by omega
    simp [← show g = (2:ℕ)^w from rfl, hd, big, g] at hd ⊢
  · have lt : z.toNat < g := by exact_mod_cast (show (z.toNat:ℤ) < (2:ℤ)^w by simpa [hz] using lt_of_not_ge big)
    simp [← show g = (2:ℕ)^w from rfl, Nat.div_eq_of_lt lt,big]

private theorem band_mask (w : ℕ) (x : ℤ) (hx : 0 ≤ x ∧ x < 2^w) :
    band x (2^w-1) = x := by
  have lt : x.toNat < 2^w := by exact_mod_cast (show (x.toNat:ℤ) < (2:ℤ)^w by simpa [hx.1] using hx.2)
  have h : ((2^w-1:ℤ)).toNat = 2^w-1 := by
    exact_mod_cast (Int.toNat_sub (m := 2^w) (n := 1))
  simp [band,h,Nat.and_two_pow_sub_one_of_lt_two_pow lt,hx.1]

/-- Maximum of corresponding unsigned fields. The high bit of each field is a guard. -/
def laneMax (w : ℕ) (ones x y : ℤ) : ℤ :=
  let g := (2:ℤ)^w
  let mask := (2^(w+1)-1) * (band (g*ones+x-y) (g*ones) / g)
  y + band x mask - band y mask

theorem laneMax_eq {p} (w : ℕ) (x y : Fin p → ℤ)
    (hx : ∀ j, 0 ≤ x j ∧ x j < 2^w) (hy : ∀ j, 0 ≤ y j ∧ y j < 2^w) :
    laneMax w (pack (2^(w+1)) (fun _ : Fin p => 1)) (pack (2^(w+1)) x) (pack (2^(w+1)) y) =
      pack (2^(w+1)) (fun j => max (x j) (y j)) := by
  let g := (2:ℤ)^w
  let b := (2:ℤ)^(w+1)
  have hg : 0 < g := by dsimp [g]; positivity
  have hb : b = 2*g := by simp [b,g,pow_succ,mul_comm]
  let flags j := if y j ≤ x j then (1:ℤ) else 0
  let mask j := (b-1)*flags j
  have xg j : 0 ≤ x j ∧ x j < g := hx j
  have yg j : 0 ≤ y j ∧ y j < g := hy j
  have guard : band (g*pack b (fun _ : Fin p => 1) + pack b x - pack b y)
      (g*pack b (fun _ : Fin p => 1)) = g*pack b flags := by
    rw [← pack_scale, ← pack_add, ← pack_sub,pack_and (w+1), ← pack_scale]
    · congr 1; funext j
      simp only [mul_one]
      rw [guard_bit w _ (by have := xg j; have := yg j; change 0 ≤ g+x j-y j; omega)
        (by have := xg j; have := yg j; change g+x j-y j < 2*g; omega)]
      change (if g ≤ g+x j-y j then g else 0) = g*flags j
      by_cases h : y j ≤ x j <;> simp [flags,h,show (g ≤ g+x j-y j) ↔ y j ≤ x j by omega]
    · intro j; change 0 ≤ g*1+x j-y j ∧ g*1+x j-y j < b
      have := xg j; have := yg j; omega
    · intro j; change 0 ≤ g*1 ∧ g*1 < b; omega
  have hm j : 0 ≤ mask j ∧ mask j < b := by
    dsimp [mask,flags]; split <;> simp <;> omega
  have bound {z : Fin p → ℤ} (h : ∀ j, 0 ≤ z j ∧ z j < g) j : 0 ≤ z j ∧ z j < b := by
    have := h j; omega
  unfold laneMax
  change pack b y + band (pack b x) ((b-1)*(_ / g)) - band (pack b y) ((b-1)*(_ / g)) = _
  rw [guard, Int.mul_ediv_cancel_left _ hg.ne', ← pack_scale]
  change pack b y + band (pack b x) (pack b mask) - band (pack b y) (pack b mask) = _
  rw [pack_and (w+1) _ _ (bound xg) hm, pack_and (w+1) _ _ (bound yg) hm, ← pack_add, ← pack_sub]
  congr 1; funext j
  by_cases h : y j ≤ x j
  · simp [mask,flags,h,band_mask (w+1) _ (bound xg j),band_mask (w+1) _ (bound yg j),b]
  · simp [mask,flags,h,band,max_eq_right (le_of_not_ge h)]

/-- Assemble independently checked row groups in their original order. -/
def appendRows {m n α} (x : Rows m α) (y : Rows n α) : Rows (m+n) α :=
  ⟨x.data ++ y.data, by simp [x.size_eq,y.size_eq]⟩

abbrev Ends := ℤ × ℤ

/-- One row of exact scaled endpoint pairs, optionally stored as binary fields in the source. -/
def unpack : ℕ → ℕ → ℤ → ℕ → ℕ → List Ends
  | 0, _, _, _, _ => []
  | n+1, bits, offs, l, h =>
      (((l % 2^bits:ℕ):ℤ)-offs, ((h % 2^bits:ℕ):ℤ)-offs) ::
        unpack n bits offs (l >>> bits) (h >>> bits)

@[simp] theorem unpack_length (n bits : ℕ) (offs : ℤ) (lo hi : ℕ) :
    (unpack n bits offs lo hi).length = n := by
  induction n generalizing lo hi with
  | zero => rfl
  | succ n ih => simp [unpack,ih]

structure InputRow (n : ℕ) (cap : ℤ) extends Rows n Ends where
  valid : data.all (fun v => decide (-cap ≤ v.1 ∧ v.1 ≤ v.2 ∧ v.2 ≤ cap)) = true

theorem InputRow.bounds {n c} (r : InputRow n c) (j : Fin n) :
    -c ≤ (r.atFin j).1 ∧ (r.atFin j).1 ≤ (r.atFin j).2 ∧ (r.atFin j).2 ≤ c :=
  of_decide_eq_true (List.all_eq_true.mp r.valid _ (List.get_mem ..))

def rowScores (b : ℤ) (r : List Ends) : Ends :=
  (horner b (r.map Prod.fst), horner b (r.map Prod.snd))

structure ScoredRow (n : ℕ) (cap b : ℤ) extends InputRow n cap where
  scores : Ends
  correct : rowScores b data = scores

theorem scores_eq {p c b} (r : ScoredRow p c b) :
    r.scores = (pack b (fun j => (r.atFin j).1), pack b (fun j => (r.atFin j).2)) := by
  rw [← r.correct,rowScores, RadixProduct.pack_list_eq, RadixProduct.pack_list_eq]
  congr 2 <;> rw [← r.collect,List.map_ofFn] <;> rfl

/-- Right-hand row scores prepared by the producer, including negative endpoint parts. -/
structure RightRow (n : ℕ) (cap b : ℤ) extends ScoredRow n cap b where
  negative : Ends
  checkedNegative : rowScores b (data.map (fun z => (min z.1 0, min z.2 0))) = negative

def RightRow.profile {n c b} (r : RightRow n c b) : Ends × Ends := (r.scores,r.negative)

theorem negative_eq {p c b} (r : RightRow p c b) :
    r.negative = (pack b (fun j => min (r.atFin j).1 0),pack b (fun j => min (r.atFin j).2 0)) := by
  rw [← r.checkedNegative,rowScores,RadixProduct.pack_list_eq,RadixProduct.pack_list_eq,← r.collect]
  simp only [List.map_ofFn]; rfl

private def upperTerm (x y : Ends) : ℤ :=
  max (x.1 * (if x.1 < 0 then y.1 else y.2)) (x.2 * (if x.2 < 0 then y.1 else y.2))

private def negBox (x : Ends) : Ends := (-x.2,-x.1)

private def upperScore (w : ℕ) (ones bias : ℤ) (x y : Ends) : ℤ :=
  laneMax w ones (bias + x.1 * (if x.1 < 0 then y.1 else y.2))
    (bias + x.2 * (if x.2 < 0 then y.1 else y.2)) - bias

private theorem product_cap {a d v z : ℤ} (hv : -a ≤ v ∧ v ≤ a) (hz : -d ≤ z ∧ z ≤ d) :
    |v*z| ≤ a*d := by rw [abs_mul]; exact mul_le_mul (abs_le.mpr hv) (abs_le.mpr hz) (abs_nonneg _) (by omega)

private theorem end_cap {c} {v : Ends} (h : -c ≤ v.1 ∧ v.1 ≤ v.2 ∧ v.2 ≤ c) (s : ℤ) :
    -c ≤ (if s < 0 then v.1 else v.2) ∧ (if s < 0 then v.1 else v.2) ≤ c := by split <;> omega

private theorem ub_cap {a d} (x y : Ends) (hx : -a ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ a)
    (hy : -d ≤ y.1 ∧ y.1 ≤ y.2 ∧ y.2 ≤ d) : |upperTerm x y| ≤ a*d := by
  have h1 := abs_le.mp (product_cap (show -a ≤ x.1 ∧ x.1 ≤ a by omega) (end_cap hy x.1))
  have h2 := abs_le.mp (product_cap (show -a ≤ x.2 ∧ x.2 ≤ a by omega) (end_cap hy x.2))
  exact abs_le.mpr ⟨h1.1.trans (le_max_left ..),max_le h1.2 h2.2⟩

private theorem neg_cap {a} (x : Ends) (hx : -a ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ a) :
    -a ≤ (negBox x).1 ∧ (negBox x).1 ≤ (negBox x).2 ∧ (negBox x).2 ≤ a := by
  dsimp [negBox]; omega

private theorem upperScore_eq {p a d} (w : ℕ) (M : ℤ) (x : Ends)
    (r : ScoredRow p d (2^(w+1)))
    (hx : -a ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ a) (hm : a*d ≤ M) (hw : 2*M < (2:ℤ)^w) :
    upperScore w (pack (2^(w+1)) (fun _ : Fin p => 1)) (pack (2^(w+1)) (fun _ : Fin p => M))
      x r.scores = pack (2^(w+1)) (fun j => upperTerm x (r.atFin j)) := by
  let b := (2:ℤ)^(w+1)
  let v (t : ℤ) (j : Fin p) := t * (if t < 0 then (r.atFin j).1 else (r.atFin j).2)
  have factor t : t * (if t < 0 then r.scores.1 else r.scores.2) = pack b (v t) := by
    rw [scores_eq]; by_cases ht : t < 0 <;> simp [v,ht,pack_scale,b]
  have bounded t (ht : -a ≤ t ∧ t ≤ a) j : 0 ≤ M+v t j ∧ M+v t j < (2:ℤ)^w := by
    have h := abs_le.mp (product_cap ht (end_cap (r.bounds j) t))
    change 0 ≤ M + t * _ ∧ M + t * _ < _
    omega
  unfold upperScore
  rw [factor,factor, ← pack_add, ← pack_add, laneMax_eq w _ _ (bounded _ (by omega)) (bounded _ (by omega)), ← pack_sub]
  congr 1; funext j; dsimp [upperTerm,v]; omega

private def profileUpper (w : ℕ) (ones bias : ℤ) (x : Ends) (y : Ends × Ends) : ℤ :=
  if 0 ≤ x.1 then x.1*y.2.2 + x.2*(y.1.2-y.2.2)
  else if x.2 ≤ 0 then x.1*y.2.1 + x.2*(y.1.1-y.2.1)
  else upperScore w ones bias x y.1

private theorem split_max (l h t : ℤ) (hl : l ≤ h) :
    l*min t 0 + h*(t-min t 0) = max (l*t) (h*t) := by
  rcases le_total t 0 with ht | ht
  · rw [min_eq_left ht,max_eq_left (mul_le_mul_of_nonpos_right hl ht)]; ring
  · rw [min_eq_right ht,max_eq_right (mul_le_mul_of_nonneg_right hl ht)]; ring

private theorem profileUpper_eq {p a d} (w : ℕ) (M : ℤ) (x : Ends)
    (r : RightRow p d (2^(w+1))) (hx : -a ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ a)
    (hm : a*d ≤ M) (hw : 2*M < (2:ℤ)^w) :
    profileUpper w (pack (2^(w+1)) (fun _ : Fin p => 1)) (pack (2^(w+1)) (fun _ : Fin p => M))
      x r.profile = pack (2^(w+1)) (fun j => upperTerm x (r.atFin j)) := by
  unfold profileUpper RightRow.profile
  split
  · rename_i ha
    rw [scores_eq,negative_eq]
    simp only [← pack_sub,← pack_scale,← pack_add]
    congr 1; funext j
    simp [upperTerm,not_lt.mpr ha,not_lt.mpr (ha.trans hx.2.1),split_max _ _ _ hx.2.1]
  · split
    · rename_i hn
      rw [scores_eq,negative_eq]
      simp only [← pack_sub,← pack_scale,← pack_add]
      congr 1; funext j
      rcases lt_or_eq_of_le hn with h | h
      · simp [upperTerm,h,(hx.2.1.trans_lt h),split_max _ _ _ hx.2.1]
      · simpa [upperTerm,h,show x.1<0 by omega] using split_max x.1 x.2 (r.atFin j).1 hx.2.1
    · exact upperScore_eq w M x r.toScoredRow hx hm hw

/-- Computes a whole row twice, once for X and once for -X, without scalar term witnesses. -/
def dotScores (w : ℕ) (ones bias : ℤ) : List Ends → List (Ends × Ends) → Ends
  | x::xs, y::ys =>
      let t := dotScores w ones bias xs ys
      (t.1 - profileUpper w ones bias (negBox x) y, t.2 + profileUpper w ones bias x y)
  | _, _ => (0,0)

theorem pack_sum {n p} (b : ℤ) (f : Fin n → Fin p → ℤ) :
    pack b (fun j => ∑ k, f k j) = ∑ k, pack b (f k) := by
  simp only [pack,Finset.sum_mul]; exact Finset.sum_comm

private theorem dotScores_eq {n p a d} (w : ℕ) (M : ℤ) (x : Fin n → Ends)
    (y : Fin n → RightRow p d (2^(w+1)))
    (hx : ∀ k, -a ≤ (x k).1 ∧ (x k).1 ≤ (x k).2 ∧ (x k).2 ≤ a)
    (hm : a*d ≤ M) (hw : 2*M < (2:ℤ)^w) :
    dotScores w (pack (2^(w+1)) (fun _ : Fin p => 1)) (pack (2^(w+1)) (fun _ : Fin p => M))
      (List.ofFn x) (List.ofFn (fun k => (y k).profile)) =
    (pack (2^(w+1)) (fun j => -∑ k, upperTerm (negBox (x k)) ((y k).atFin j)),
     pack (2^(w+1)) (fun j => ∑ k, upperTerm (x k) ((y k).atFin j))) := by
  induction n with
  | zero => simp [dotScores,pack]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,dotScores,
      ih (fun k => x k.succ) (fun k => y k.succ) (fun k => hx _),
      profileUpper_eq w M _ _ (neg_cap _ (hx 0)) hm hw, profileUpper_eq w M _ _ (hx 0) hm hw]
    simp only [Fin.sum_univ_succ, ← pack_sub, ← pack_add]
    congr 2 <;> funext j <;> ring

structure Config (n p : ℕ) where
  w : ℕ
  a : ℤ
  d : ℤ
  c : ℤ
  M : ℤ
  ones : ℤ
  termCap : a*d ≤ M
  sumCap : n*(a*d) ≤ M
  outputCap : c ≤ M
  guardSize : 2*M < 2^w
  checkedOnes : horner (2^(w+1)) (List.replicate p 1) = ones

abbrev Config.base {n p} (s : Config n p) : ℤ := 2^(s.w+1)

theorem ones_eq {n p} (s : Config n p) : s.ones = pack s.base (fun _ : Fin p => 1) := by
  rw [← s.checkedOnes,RadixProduct.pack_list_eq,List.ofFn_const]

theorem compare_ok {p} (w : ℕ) (M : ℤ) (x y : Fin p → ℤ)
    (hx : ∀ j, |x j| ≤ M) (hy : ∀ j, |y j| ≤ M) (hw : 2*M < (2:ℤ)^w)
    (h : let b := (2:ℤ)^(w+1); let o := pack b (fun _ : Fin p => 1)
         laneMax w o (M*o + pack b x) (M*o + pack b y) = M*o + pack b y) :
    ∀ j, x j ≤ y j := by
  dsimp only at h
  have bias : M*pack (2^(w+1)) (fun _ : Fin p => 1) = pack (2^(w+1)) (fun _ : Fin p => M) := by
    rw [← pack_scale]; simp
  have pos {f : Fin p → ℤ} (hf : ∀ j, |f j| ≤ M) j : 0 ≤ M+f j ∧ M+f j < (2:ℤ)^w := by
    have := abs_le.mp (hf j); omega
  rw [bias, ← pack_add, ← pack_add, laneMax_eq w _ _ (pos hx) (pos hy)] at h
  have hh := eq_of_pack_eq (by positivity) _ _ (fun j => by
    have := pos hx j; have := pos hy j
    rw [abs_lt]; simp only [pow_succ]; omega) h
  intro j; have := hh j; omega

def rowOK {n p} (s : Config n p) (left : List Ends) (right : List (Ends × Ends)) (out : Ends) : Prop :=
  let bias := s.M*s.ones
  let prod := dotScores s.w s.ones bias left right
  laneMax s.w s.ones (bias+out.1) (bias+prod.1) = bias+prod.1 ∧
    laneMax s.w s.ones (bias+prod.2) (bias+out.2) = bias+out.2
instance {n p} (s : Config n p) (l : List Ends) (r : List (Ends × Ends)) (o : Ends) : Decidable (rowOK s l r o) := by
  unfold rowOK; infer_instance

structure CheckedRow {n p} (s : Config n p) (right : Rows n (RightRow p s.d s.base)) where
  lhs : InputRow n s.a
  out : ScoredRow p s.c s.base
  checked : rowOK s lhs.data (right.data.map RightRow.profile) out.scores

private theorem row_bounds {n p} (s : Config n p) (r : Rows n (RightRow p s.d s.base))
    (l : CheckedRow s r) (j : Fin p) :
    (l.out.atFin j).1 ≤ -∑ k, upperTerm (negBox (l.lhs.atFin k)) ((r.atFin k).atFin j) ∧
    (∑ k, upperTerm (l.lhs.atFin k) ((r.atFin k).atFin j)) ≤ (l.out.atFin j).2 := by
  let x := l.lhs.atFin
  let y := r.atFin
  let lower (j : Fin p) := -∑ k, upperTerm (negBox (x k)) ((y k).atFin j)
  let upper (j : Fin p) := ∑ k, upperTerm (x k) ((y k).atFin j)
  have sumBound (v : Fin n → ℤ) (h : ∀ k, |v k| ≤ s.a*s.d) : |∑ k, v k| ≤ s.M := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun k _ => h k)).trans (by simpa using s.sumCap)
  have hl j : |lower j| ≤ s.M := by
    dsimp [lower]; rw [abs_neg]; exact sumBound _ (fun k => ub_cap _ _ (neg_cap _ (l.lhs.bounds k)) ((y k).bounds j))
  have hu j : |upper j| ≤ s.M := sumBound _ (fun k => ub_cap _ _ (l.lhs.bounds k) ((y k).bounds j))
  have dot := dotScores_eq s.w s.M x y l.lhs.bounds s.termCap s.guardSize
  have rights : List.ofFn (fun k => (y k).profile) = r.data.map RightRow.profile := by
    rw [← r.collect,List.map_ofFn]; rfl
  rw [rights,show List.ofFn x = l.lhs.data from l.lhs.collect,
    ← ones_eq s, show pack s.base (fun _ : Fin p => s.M) = s.M*s.ones by
      rw [ones_eq,← pack_scale]; simp] at dot
  have ok := l.checked
  unfold rowOK at ok
  dsimp only at ok
  rw [dot,scores_eq] at ok
  have cap := s.outputCap
  constructor
  · apply compare_ok s.w s.M (fun t => (l.out.atFin t).1) lower _ hl s.guardSize _ j
    · intro t; have := l.out.bounds t; rw [abs_le]; omega
    · simpa only [← ones_eq s] using ok.1
  · apply compare_ok s.w s.M upper (fun t => (l.out.atFin t).2) hu _ s.guardSize _ j
    · intro t; have := l.out.bounds t; rw [abs_le]; omega
    · simpa only [← ones_eq s] using ok.2

def model (z : Ends) (d : ℕ) : Box := ⟨(z.1:ℚ)/d,(z.2:ℚ)/d⟩

def leftBoxes {m n p} {s : Config n p} {r} (rows : Rows m (CheckedRow s r)) (da : ℕ) : Boxes m n :=
  fun i k => model ((rows.atFin i).lhs.atFin k) da
def rightBoxes {n p c b} (r : Rows n (RightRow p c b)) (db : ℕ) : Boxes n p :=
  fun k j => model ((r.atFin k).atFin j) db
def outputBoxes {m n p} {s : Config n p} {r} (rows : Rows m (CheckedRow s r)) (da db : ℕ) : Boxes m p :=
  fun i j => model ((rows.atFin i).out.atFin j) (da*db)

theorem model_valid {v : Ends} (h : v.1 ≤ v.2) (d : ℕ) : (model v d).lo ≤ (model v d).hi :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem left_valid {m n p} {s : Config n p} {r} (rows : Rows m (CheckedRow s r)) (da : ℕ) :
    Valid (leftBoxes rows da) := fun i k => model_valid ((rows.atFin i).lhs.bounds k).2.1 da
theorem right_valid {n p c b} (r : Rows n (RightRow p c b)) (db : ℕ) :
    Valid (rightBoxes r db) := fun k j => model_valid ((r.atFin k).bounds j).2.1 db

private theorem scaled_mem {e : Ends} {d : ℕ} {x : ℝ} (hd : 0 < d) (h : (model e d).Holds x) :
    (e.1:ℝ) ≤ x*d ∧ x*d ≤ (e.2:ℝ) := by
  have h' : (e.1:ℝ)/d ≤ x ∧ x ≤ (e.2:ℝ)/d := by simpa [model,Box.Holds] using h
  exact ⟨(div_le_iff₀ (by exact_mod_cast hd)).mp h'.1,(le_div_iff₀ (by exact_mod_cast hd)).mp h'.2⟩

private theorem real_upper (x y : Ends) {u v : ℝ} (hx : (x.1:ℝ) ≤ u ∧ u ≤ (x.2:ℝ))
    (hy : (y.1:ℝ) ≤ v ∧ v ≤ (y.2:ℝ)) : u*v ≤ (upperTerm x y:ℝ) := by
  have h (t : ℤ) : (t:ℝ)*v ≤ ((t*(if t<0 then y.1 else y.2):ℤ):ℝ) := by
    by_cases ht : t < 0
    · simpa [ht] using mul_le_mul_of_nonpos_left hy.1 (show (t:ℝ) ≤ 0 by exact_mod_cast ht.le)
    · simpa [ht] using mul_le_mul_of_nonneg_left hy.2 (show (0:ℝ) ≤ t by exact_mod_cast le_of_not_gt ht)
  unfold upperTerm; push_cast
  rcases le_total 0 v with hv | hv
  · exact (mul_le_mul_of_nonneg_right hx.2 hv).trans ((h x.2).trans (by exact_mod_cast le_max_right ..))
  · exact (mul_le_mul_of_nonpos_right hx.1 hv).trans ((h x.1).trans (by exact_mod_cast le_max_left ..))

theorem enclosed {m n p} (s : Config n p) (r : Rows n (RightRow p s.d s.base))
    (rows : Rows m (CheckedRow s r)) {da db : ℕ} (ha : 0 < da) (hb : 0 < db)
    (X : Family (leftBoxes rows da)) (Y : Family (rightBoxes r db)) :
    Encloses (outputBoxes rows da db) (X.val*Y.val) := by
  intro i j
  let row := rows.atFin i
  let u k := X.val i k * (da:ℝ)
  let v k := Y.val k j * (db:ℝ)
  have hx k := scaled_mem (e:=row.lhs.atFin k) ha (X.property i k)
  have hy k := scaled_mem (e:=(r.atFin k).atFin j) hb (Y.property k j)
  have upper k := real_upper _ _ (hx k) (hy k)
  have lower k := real_upper (negBox (row.lhs.atFin k)) _ (u:=-u k) (by
    have h := hx k; dsimp [negBox,u]; push_cast; constructor <;> linarith) (hy k)
  have eq : (X.val*Y.val) i j * ((da:ℝ)*db) = ∑ k, u k * v k := by
    rw [Matrix.mul_apply,Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; dsimp [u,v]; ring
  have h := row_bounds s r row j
  have pos : (0:ℝ) < (da:ℝ)*db := by positivity
  change (model (row.out.atFin j) (da*db)).Holds _
  unfold Box.Holds model
  push_cast
  rw [div_le_iff₀ pos, le_div_iff₀ pos,eq]
  constructor
  · have hs := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => (show
        -u k * v k ≤ _ from lower k))
    simp only [neg_mul,Finset.sum_neg_distrib] at hs
    have hb' : ((row.out.atFin j).1:ℝ) ≤ -∑ k, (upperTerm (negBox (row.lhs.atFin k)) ((r.atFin k).atFin j):ℝ) := by exact_mod_cast h.1
    linarith
  · have hh : (∑ k, (upperTerm (row.lhs.atFin k) ((r.atFin k).atFin j):ℝ)) ≤ ((row.out.atFin j).2:ℝ) := by exact_mod_cast h.2
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun k _ => upper k)).trans hh

end Intval2Lean.PackedInterval
