import Intval2Lean.PackedInterval

namespace Intval2Lean.PackedInterval.Bulk
open RadixProduct

private def digit (stride x j : ℕ) := (x >>> (stride*j)) % 2^stride

private theorem digit_succ (stride x j : ℕ) : digit stride x (j+1) = digit stride (x >>> stride) j := by
  simp [digit,Nat.mul_succ,Nat.add_comm,Nat.shiftRight_add]

private theorem pack_digits {p stride x : ℕ} (h : x < (2^stride)^p) :
    pack (2^stride) (fun j : Fin p => (digit stride x j.val : ℤ)) = x := by
  induction p generalizing x with
  | zero =>
    simp only [pow_zero,Nat.lt_one_iff] at h
    simp [h,pack]
  | succ p ih =>
    have small : x >>> stride < (2^stride)^p := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ] using h
    rw [pack_succ]
    simp only [Fin.val_succ,digit_succ,ih small]
    change ((x % 2^stride : ℕ):ℤ) + (2:ℤ)^stride * (x >>> stride : ℕ) = x
    rw [Nat.shiftRight_eq_div_pow]
    exact_mod_cast Nat.mod_add_div x (2^stride)

private theorem ones {n p : ℕ} (s : Config n p) : pack s.base (fun _ : Fin p => 1) = s.ones := by
  rw [pack_list_eq,List.ofFn_const,s.checkedOnes]

private theorem pack_const {p} (b a : ℤ) : pack b (fun _ : Fin p => a) = a*pack b (fun _ : Fin p => 1) := by
  simp [pack,Finset.mul_sum]

private theorem pack_add {p} (b : ℤ) (x y : Fin p → ℤ) :
    pack b (fun j => x j + y j) = pack b x + pack b y := by
  simp [pack,add_mul,Finset.sum_add_distrib]
private theorem pack_sub {p} (b : ℤ) (x y : Fin p → ℤ) :
    pack b (fun j => x j - y j) = pack b x - pack b y := by
  simp [pack,sub_mul,Finset.sum_sub_distrib]

/-- Each column stores a biased lower endpoint and a nonnegative width.
    The low-bit mask bounds all fields even for an arbitrary pair of words. -/
structure Layout {n p : ℕ} (s : Config n p) (cap : ℤ) where
  width : ℕ
  offset : ℤ
  mask : ℕ
  bitsFit : width ≤ s.w+1
  lowerRoom : offset ≤ cap
  upperRoom : 2*((2:ℤ)^width-1)-offset ≤ cap
  guardRoom : 2*cap < (2:ℤ)^s.w
  mask_eq : mask = ((2:ℕ)^width-1)*s.ones.toNat

private def field (stride width x j : ℕ) := digit stride x j &&& (2^width-1)

private theorem field_bounds (s w x j : ℕ) : 0 ≤ (field s w x j:ℤ) ∧ (field s w x j:ℤ) ≤ (2:ℤ)^w-1 := by
  have h : (digit s x j) &&& (2^w-1) ≤ (2^w-1) := Nat.and_le_right
  have p : 0 < (2:ℕ)^w := by positivity
  constructor
  · positivity
  · have h1 : field s w x j + 1 ≤ (2:ℕ)^w := by dsimp [field]; omega
    have h2 : (field s w x j:ℤ) + 1 ≤ (2:ℤ)^w := by exact_mod_cast h1
    omega

private theorem field_score {n p cap} {s : Config n p} (e : Layout s cap) (x : ℕ) (h : x < (2^(s.w+1))^p) :
    pack s.base (fun j : Fin p => (field (s.w+1) e.width x j.val:ℤ)) = ((x &&& e.mask : ℕ):ℤ) := by
  let d (j : Fin p) := digit (s.w+1) x j.val
  let m := 2^e.width-1
  have hd (j) : d j < 2^(s.w+1) := Nat.mod_lt _ (by positivity)
  have hm : m < 2^(s.w+1) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) e.bitsFit
    dsimp [m]; have : 0 < (2:ℕ)^e.width := by positivity
    omega
  have hb := pack_and_nat (s.w+1) d (fun _ => m) hd (fun _ => hm)
  have hmask : (pack s.base (fun _ : Fin p => (m:ℤ))).toNat = e.mask := by
    have hones : 0 ≤ s.ones := by
      rw [← ones s]; apply Finset.sum_nonneg; intro _ _; simp [Config.base]
    rw [pack_const,ones, e.mask_eq,Int.toNat_mul (by positivity) hones, Int.toNat_natCast]
  change (((pack s.base (fun j => (d j:ℤ))).toNat &&& (pack s.base (fun _ : Fin p => (m:ℤ))).toNat : ℕ):ℤ) = _ at hb
  rw [hmask,show pack s.base (fun j => (d j:ℤ)) = x from pack_digits h,Int.toNat_natCast] at hb
  exact hb.symm

private def cell {n p cap} {s : Config n p} (e : Layout s cap) (l v : ℕ) (j : Fin p) : Ends :=
  let low : ℤ := field (s.w+1) e.width l j.val - e.offset
  (low,low + field (s.w+1) e.width v j.val)

private theorem cell_bounds {n p cap} {s : Config n p} (e : Layout s cap) (l v : ℕ) (j : Fin p) :
    -cap ≤ (cell e l v j).1 ∧ (cell e l v j).1 ≤ (cell e l v j).2 ∧ (cell e l v j).2 ≤ cap := by
  have h := field_bounds (s.w+1) e.width l j.val
  have g := field_bounds (s.w+1) e.width v j.val
  have := e.upperRoom; have := e.lowerRoom
  dsimp [cell]; omega

private def boundsRow {n p cap} {s : Config n p} (e : Layout s cap) (l v : ℕ) : InputRow p cap where
  data := List.ofFn (cell e l v)
  size_eq := List.length_ofFn
  valid := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact decide_eq_true (cell_bounds e l v i)

private def values {n p cap} {s : Config n p} (e : Layout s cap) (l v : ℕ) : Ends :=
  let lo := ((l &&& e.mask : ℕ):ℤ) - e.offset*s.ones
  (lo, lo + ((v &&& e.mask : ℕ):ℤ))

private theorem cell_scores {n p cap} {s : Config n p} (e : Layout s cap) (l v : ℕ)
    (hl : l < (2^(s.w+1))^p) (hv : v < (2^(s.w+1))^p) :
    rowScores s.base (boundsRow e l v).data = values e l v := by
  unfold rowScores boundsRow
  simp only [List.map_ofFn, ← pack_list_eq,Function.comp_def]
  have lo : pack s.base (fun j => (cell e l v j).1) = (values e l v).1 := by
    change pack s.base (fun j : Fin p => (field (s.w+1) e.width l j.val:ℤ)-e.offset) = _
    rw [pack_sub,field_score e _ hl, pack_const,ones]; rfl
  refine Prod.ext lo ?_
  change pack s.base (fun j : Fin p => (cell e l v j).1+(field (s.w+1) e.width v j.val:ℤ)) = _
  rw [pack_add,lo,field_score e _ hv]; rfl

/-- Construct a checked row with a known score for each endpoint. -/
def scored {n p cap} {s : Config n p} (e : Layout s cap) (l v : ℕ) (z : Ends)
    (hl : l < (2^(s.w+1))^p) (hv : v < (2^(s.w+1))^p) (hz : values e l v = z) :
    ScoredRow p cap s.base where
  toInputRow := boundsRow e l v
  scores := z
  correct := (cell_scores e l v hl hv).trans hz

private def negScore {n p} (s : Config n p) (cap z : ℤ) : ℤ :=
  let t := cap*s.ones
  z - (laneMax s.w s.ones (t+z) t - t)

private theorem negScore_eq {n p cap} {s : Config n p} (e : Layout s cap) (v : Fin p → ℤ)
    (bounds : ∀ j, -cap ≤ v j ∧ v j ≤ cap) :
    negScore s cap (pack s.base v) = pack s.base (fun j => min (v j) 0) := by
  have here : cap*s.ones = pack s.base (fun _ : Fin p => cap) := by rw [pack_const,ones]
  have vsmall j : 0 ≤ cap+v j ∧ cap+v j < (2:ℤ)^s.w := by
    have := bounds j; have := e.guardRoom; omega
  by_cases hp : p = 0
  · subst p
    simp [negScore,← ones s,pack,laneMax]
  have cpos : 0 ≤ cap := by have := bounds ⟨0,by omega⟩; omega
  have csmall (_j : Fin p) : 0 ≤ cap ∧ cap < (2:ℤ)^s.w := by have := e.guardRoom; omega
  dsimp only [negScore]
  rw [here,← pack_add,← ones s,laneMax_eq s.w _ _ vsmall csmall,← pack_sub,← pack_sub]
  congr 1
  funext i
  by_cases h : v i ≤ 0 <;> simp [min_def,max_def,h]

/-- For the right factor, pack all entrywise negative parts by two packed maxima. -/
def right {n p cap} {s : Config n p} (e : Layout s cap) (l v : ℕ) (z neg : Ends)
    (hl : l < (2^(s.w+1))^p) (hv : v < (2^(s.w+1))^p) (hz : values e l v = z)
    (hneg : (negScore s cap z.1, negScore s cap z.2) = neg) : RightRow p cap s.base where
  toScoredRow := scored e l v z hl hv hz
  negative := neg
  checkedNegative := by
    have eqs := (cell_scores e l v hl hv).trans hz
    simp only [rowScores, boundsRow, List.map_ofFn, ← pack_list_eq, Function.comp_def] at eqs
    rw [← hneg]
    simp only [rowScores,scored,boundsRow,List.map_ofFn, ← pack_list_eq, Function.comp_def]
    rw [← eqs]
    congr 1
    · exact (negScore_eq e _ (fun j => ⟨(cell_bounds e l v j).1, (cell_bounds e l v j).2.1.trans (cell_bounds e l v j).2.2⟩)).symm
    · exact (negScore_eq e _ (fun j => ⟨(cell_bounds e l v j).1.trans (cell_bounds e l v j).2.1,(cell_bounds e l v j).2.2⟩)).symm

end Intval2Lean.PackedInterval.Bulk
