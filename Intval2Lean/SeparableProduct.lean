import Intval2Lean.PackedInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Intval2Lean.SeparableProduct

/- Four ordinary rational products bound a signed interval matrix product.
   All endpoint transforms below are doubled, so no input rounding is needed. -/
def mid (a : Box) := a.lo + a.hi
def rad (a : Box) := a.hi - a.lo
def magSum (a : Box) := |a.lo| + |a.hi|
def magDiff (a : Box) := |a.hi| - |a.lo|

private def pos (x : ℚ) := max x 0
private theorem pos_nonneg (x : ℚ) : 0 ≤ pos x := le_max_right ..
private theorem pos_mono {x y : ℚ} (h : x ≤ y) : pos x ≤ pos y := max_le_max_right 0 h
private theorem pos_expr (x : ℚ) : pos x = (x+|x|)/2 := by
  rcases le_total 0 x with h | h
  · simp [pos, max_eq_left h, abs_of_nonneg h]
  · simp [pos, max_eq_right h, abs_of_nonpos h]

private theorem product_mono {x y a b : ℚ} (hx : x ≤ a) (hy : y ≤ b) :
    pos x * pos y ≤ pos a * pos b :=
  mul_le_mul (pos_mono hx) (pos_mono hy) (pos_nonneg _) (pos_nonneg _)

private def term (a b : Box) : Box :=
  let c := mid a * mid b + magDiff a * magDiff b
  let r := magSum a * rad b + rad a * magSum b
  ⟨(c-r)/4, (c+r)/4⟩

private theorem contains {a b : Box} {x y : ℚ}
    (hx : a.lo ≤ x ∧ x ≤ a.hi) (hy : b.lo ≤ y ∧ y ≤ b.hi) :
    (term a b).ContainsRat (x*y) := by
  have bound {xp xn yp yn xl xu nl nu yl yu ml mu : ℚ}
      (ha : xl*yl ≤ xp*yp) (hb : nl*ml ≤ xn*yn)
      (hc : xp*yn ≤ xu*mu) (hd : xn*yp ≤ nu*yu) :
      xl*yl + nl*ml - xu*mu - nu*yu ≤ (xp-xn)*(yp-yn) := by nlinarith only [ha,hb,hc,hd]
  have low := bound (product_mono hx.1 hy.1) (product_mono (neg_le_neg hx.2) (neg_le_neg hy.2))
    (product_mono hx.2 (neg_le_neg hy.1)) (product_mono (neg_le_neg hx.1) hy.2)
  have high := bound (product_mono (neg_le_neg hx.2) hy.1) (product_mono hx.1 (neg_le_neg hy.2))
    (product_mono (neg_le_neg hx.1) (neg_le_neg hy.1)) (product_mono hx.2 hy.2)
  simp only [pos_expr, abs_neg] at low high
  constructor
  · dsimp [term, mid, magDiff, magSum, rad]
    nlinarith only [low]
  · dsimp [term, mid, magDiff, magSum, rad]
    nlinarith only [high]

private theorem corners (a b : Box) (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    a.MulOK b (term a b) :=
  ⟨contains ⟨le_rfl,ha⟩ ⟨le_rfl,hb⟩,contains ⟨le_rfl,ha⟩ ⟨hb,le_rfl⟩,
   contains ⟨ha,le_rfl⟩ ⟨le_rfl,hb⟩,contains ⟨ha,le_rfl⟩ ⟨hb,le_rfl⟩⟩

def productBox {m n p} (a : Boxes m n) (b : Boxes n p) : Boxes m p :=
  let c := a.map mid * b.map mid + a.map magDiff * b.map magDiff
  let r := a.map magSum * b.map rad + a.map rad * b.map magSum
  fun i j => ⟨(c i j-r i j)/4, (c i j+r i j)/4⟩

theorem enclosed {m n p} {a : Boxes m n} {b : Boxes n p} (ha : Valid a) (hb : Valid b)
    (X : Family a) (Y : Family b) : Encloses (productBox a b) (X.val * Y.val) := by
  apply enclosed_mul (fun i j k => term (a i k) (b k j)) _ X Y
  intro i j
  refine ⟨fun k => corners _ _ (ha i k) (hb k j), ?_, ?_⟩ <;>
    simp [productBox, term, Matrix.mul_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      div_eq_mul_inv, ← Finset.sum_mul]

abbrev IBoxes (m n : ℕ) := Matrix (Fin m) (Fin n) PackedInterval.Ends
def zm (a : PackedInterval.Ends) := a.1 + a.2
def zr (a : PackedInterval.Ends) := a.2 - a.1
def ze (a : PackedInterval.Ends) := |a.1| + |a.2|
def zd (a : PackedInterval.Ends) := |a.2| - |a.1|

def centerZ {m n p} (a : IBoxes m n) (b : IBoxes n p) :=
  a.map zm * b.map zm + a.map zd * b.map zd
def radiusZ {m n p} (a : IBoxes m n) (b : IBoxes n p) :=
  a.map ze * b.map zr + a.map zr * b.map ze
def scaledBoxes {m n} (a : IBoxes m n) (d : ℕ) : Boxes m n :=
  fun i j => PackedInterval.model (a i j) d

private def castBox (a : PackedInterval.Ends) : Box := ⟨a.1,a.2⟩

private theorem scale_mem {d : ℕ} (hd : 0 < d) {x : ℝ} {v : PackedInterval.Ends}
    (hx : (PackedInterval.model v d).Holds x) : (castBox v).Holds (x*d) := by
  have h : (v.1:ℝ) / d ≤ x ∧ x ≤ (v.2:ℝ) / d := by
    simpa [PackedInterval.model,Box.Holds] using hx
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  simpa [Box.Holds,castBox] using And.intro ((div_le_iff₀ hd').mp h.1) ((le_div_iff₀ hd').mp h.2)

private theorem scalar_scaled {x y : ℝ} {a b : PackedInterval.Ends} {da db : ℕ}
    (hda : 0 < da) (hdb : 0 < db)
    (ha : a.1 ≤ a.2) (hb : b.1 ≤ b.2)
    (hx : (PackedInterval.model a da).Holds x) (hy : (PackedInterval.model b db).Holds y) :
    (((zm a*zm b + zd a*zd b - (ze a*zr b + zr a*ze b) : ℤ):ℝ) ≤ 4*(x*y)*(da*db) ∧
     4*(x*y)*(da*db) ≤ ((zm a*zm b + zd a*zd b + (ze a*zr b + zr a*ze b) : ℤ):ℝ)) := by
  have oa : (castBox a).lo ≤ (castBox a).hi := by change (a.1:ℚ) ≤ a.2; exact_mod_cast ha
  have ob : (castBox b).lo ≤ (castBox b).hi := by change (b.1:ℚ) ≤ b.2; exact_mod_cast hb
  have h := Box.holds_mul (scale_mem hda hx) (scale_mem hdb hy) (corners _ _ oa ob)
  simp [Box.Holds,term,mid,magDiff,magSum,rad,castBox] at h
  simp only [zm,zd,zr,ze,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_abs]
  constructor <;> linarith [h.1,h.2]

theorem scaled_enclosed {m n p} (a : IBoxes m n) (b : IBoxes n p) (c : IBoxes m p)
    (da db : ℕ) (hda : 0 < da) (hdb : 0 < db)
    (ha : ∀ i k, (a i k).1 ≤ (a i k).2) (hb : ∀ k j, (b k j).1 ≤ (b k j).2)
    (hl : ∀ i j, 4 * (c i j).1 ≤ centerZ a b i j - radiusZ a b i j)
    (hu : ∀ i j, centerZ a b i j + radiusZ a b i j ≤ 4 * (c i j).2)
    (X : Family (scaledBoxes a da)) (Y : Family (scaledBoxes b db)) :
    Encloses (scaledBoxes c (da*db)) (X.val*Y.val) := by
  intro i j
  have h k := scalar_scaled hda hdb (ha i k) (hb k j) (X.property i k) (Y.property k j)
  have low := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => (h k).1)
  have high := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => (h k).2)
  have lower : ((4 * (c i j).1 : ℤ):ℝ) ≤ ((centerZ a b i j - radiusZ a b i j : ℤ):ℝ) := by exact_mod_cast hl i j
  have upper : ((centerZ a b i j + radiusZ a b i j : ℤ):ℝ) ≤ ((4 * (c i j).2 : ℤ):ℝ) := by exact_mod_cast hu i j
  simp [centerZ,radiusZ,Matrix.mul_apply] at lower upper
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at low high
  have hd : 0 < (da:ℝ) * (db:ℝ) := mul_pos (by exact_mod_cast hda) (by exact_mod_cast hdb)
  have scaledL : ((c i j).1:ℝ) ≤ (∑ k, X.val i k * Y.val k j)*(da*db) := by
    linarith only [lower.trans low]
  have scaledU : (∑ k, X.val i k * Y.val k j)*(da*db) ≤ ((c i j).2:ℝ) := by
    linarith only [high.trans upper]
  simpa [scaledBoxes, PackedInterval.model, Box.Holds, Matrix.mul_apply] using
    And.intro ((div_le_iff₀ hd).mpr scaledL) ((le_div_iff₀ hd).mpr scaledU)

end Intval2Lean.SeparableProduct
