import Intval2Lean.BulkRows
import Intval2Lean.SeparableProduct
import Intval2Lean.LiteralBlock

namespace Intval2Lean.PackedSeparable
open RadixProduct PackedInterval SeparableProduct

inductive Channel where
  | mid | magDiff | magSum | rad
  deriving DecidableEq, Repr

def coeff : Channel → Ends → ℤ
  | .mid => zm
  | .magDiff => zd
  | .magSum => ze
  | .rad => zr

def partner : Channel → Channel
  | .mid => .mid
  | .magDiff => .magDiff
  | .magSum => .rad
  | .rad => .magSum

def appendInput {m n c} (x : InputRow m c) (y : InputRow n c) : InputRow (m+n) c :=
  ⟨appendRows x.toRows y.toRows, by simp only [appendRows,List.all_append,x.valid,y.valid,Bool.and_self]⟩

/-- Restore an operand list while preserving the straight-line value term. -/
def bindLeft {a b} (v : LiteralDot.Checked a b) (left : List ℤ) (h : left = a) :
    LiteralDot.Checked left b where
  value := v.value
  length_eq := by rw [h]; exact v.length_eq
  correct := by rw [h]; exact v.correct

/-- Gluing two small input/check pairs requires no reduction of either list. -/
def joinLeft {m n c b d} (f : Ends → ℤ) (x : InputRow m c) (y : InputRow n c)
    (v : LiteralDot.Checked (x.data.map f) b) (w : LiteralDot.Checked (y.data.map f) d) :
    LiteralDot.Checked ((appendInput x y).data.map f) (b ++ d) :=
  bindLeft (v.join w) _ (List.map_append ..)

/-- Convert two packed endpoints and their entrywise negative parts into a
    packed transformed row. This uses only linear operations on four integers. -/
def score {p d b} (t : Channel) (r : RightRow p d b) : ℤ :=
  let l := r.scores.1
  let h := r.scores.2
  let al := l-2*r.negative.1
  let ah := h-2*r.negative.2
  match t with
  | .mid => l+h
  | .magDiff => ah-al
  | .magSum => al+ah
  | .rad => h-l

private theorem abs_negpart (a : ℤ) : a - 2*min a 0 = |a| := by
  rcases le_total a 0 with h | h
  · rw [min_eq_left h,abs_of_nonpos h]; ring
  · rw [min_eq_right h,abs_of_nonneg h]; ring

theorem score_eq {p d b} (t : Channel) (r : RightRow p d b) :
    score t r = pack b (fun j => coeff t (r.atFin j)) := by
  cases t <;> simp [score,coeff,zm,zd,ze,zr,scores_eq,negative_eq,
    ← pack_sub,← pack_add,← pack_scale,abs_negpart]

private theorem listDot {n} (x y : Fin n → ℤ) :
    RadixProduct.dot (List.ofFn x) (List.ofFn y) = ∑ k, x k*y k := by
  induction n with
  | zero => simp [RadixProduct.dot]
  | succ n ih => simp only [List.ofFn_succ,RadixProduct.dot,Fin.sum_univ_succ,ih]

def sumAt {n p a d b} (t : Channel) (l : InputRow n a) (r : Rows n (RightRow p d b)) (j : Fin p) : ℤ :=
  ∑ k, coeff t (l.atFin k) * coeff (partner t) ((r.atFin k).atFin j)

theorem dot_as_pack {n p a d b} (t : Channel) (l : InputRow n a) (r : Rows n (RightRow p d b)) :
    RadixProduct.dot (l.data.map (coeff t)) (r.data.map (score (partner t))) = pack b (sumAt t l r) := by
  unfold sumAt
  rw [← l.collect,← r.collect,List.map_ofFn,List.map_ofFn,listDot, pack_sum]
  apply Finset.sum_congr rfl; intro k _
  simp [score_eq,pack_scale]

private theorem coeff_bound {c} (t : Channel) (x : Ends) (h : -c ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ c) :
    |coeff t x| ≤ 2*c := by
  have hl : |x.1| ≤ c := abs_le.mpr ⟨h.1,h.2.1.trans h.2.2⟩
  have hh : |x.2| ≤ c := abs_le.mpr ⟨h.1.trans h.2.1,h.2.2⟩
  have := abs_nonneg x.1; have := abs_nonneg x.2
  cases t <;> simp only [coeff,zm,zd,ze,zr,abs_le] <;> omega

private theorem sum_bound {n p a d b} (t : Channel) (l : InputRow n a) (r : Rows n (RightRow p d b)) (j : Fin p) :
    |sumAt t l r j| ≤ n*(4*a*d) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, 4*a*d := by
        apply Finset.sum_le_sum; intro k _
        rw [abs_mul]
        have u := coeff_bound t _ (l.bounds k)
        have v := coeff_bound (partner t) _ ((r.atFin k).bounds j)
        have h := mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u)
        convert h using 1; ring
    _ = _ := by simp

structure Limits {n p} (s : Config n p) where
  form : 4*(n*(4*s.a*s.d)) ≤ s.M
  output : 4*s.c ≤ s.M

def low (z : Channel → ℤ) := z .mid + z .magDiff - (z .magSum + z .rad)
def high (z : Channel → ℤ) := z .mid + z .magDiff + (z .magSum + z .rad)

def Compare {n p} (s : Config n p) (x y : ℤ) : Prop :=
  let o := s.M*s.ones
  laneMax s.w s.ones (o+x) (o+y) = o+y

instance {n p} (s : Config n p) (x y : ℤ) : Decidable (Compare s x y) := by unfold Compare; infer_instance

structure CheckedRow {n p} (s : Config n p) (r : Rows n (RightRow p s.d s.base)) where
  lhs : InputRow n s.a
  out : ScoredRow p s.c s.base
  products : Channel → ℤ
  verified : ∀ t, RadixProduct.dot (lhs.data.map (coeff t)) (r.data.map (score (partner t))) = products t
  lower : Compare s (4*out.scores.1) (low products)
  upper : Compare s (high products) (4*out.scores.2)

private theorem rows_le {n p} (s : Config n p) (lim : Limits s) (r : Rows n (RightRow p s.d s.base))
    (v : CheckedRow s r) (j : Fin p) :
    4*(v.out.atFin j).1 ≤ low (fun t => sumAt t v.lhs r j) ∧
       high (fun t => sumAt t v.lhs r j) ≤ 4*(v.out.atFin j).2 := by
  let f (t : Channel) := sumAt t v.lhs r
  have hp t : v.products t = pack s.base (f t) := (v.verified t).symm.trans (dot_as_pack t _ _)
  have hl : low v.products = pack s.base (fun j => low (fun t => f t j)) := by
    simp [low,hp,← pack_add,← pack_sub]
  have hu : high v.products = pack s.base (fun j => high (fun t => f t j)) := by
    simp [high,hp,← pack_add]
  have hc {x : ℤ} (h : -s.c ≤ x ∧ x ≤ s.c) : |4*x| ≤ s.M := by
    rw [abs_le]; have := lim.output; omega
  have bounds j : |low (fun t => f t j)| ≤ s.M ∧ |high (fun t => f t j)| ≤ s.M := by
    have ha := abs_le.mp (sum_bound .mid v.lhs r j)
    have hb := abs_le.mp (sum_bound .magDiff v.lhs r j)
    have he := abs_le.mp (sum_bound .magSum v.lhs r j)
    have hr := abs_le.mp (sum_bound .rad v.lhs r j)
    have := lim.form
    dsimp only [low,high,f]; rw [abs_le,abs_le]; omega
  constructor
  · apply compare_ok s.w s.M (fun j => 4*(v.out.atFin j).1) (fun j => low (fun t => f t j))
      (fun j => hc ⟨(v.out.bounds j).1,(v.out.bounds j).2.1.trans (v.out.bounds j).2.2⟩)
      (fun j => (bounds j).1) s.guardSize _ j
    have ok := v.lower
    unfold Compare at ok
    simpa only [← ones_eq s, ← hl, pack_scale,scores_eq] using ok
  · apply compare_ok s.w s.M (fun j => high (fun t => f t j)) (fun j => 4*(v.out.atFin j).2)
      (fun j => (bounds j).2)
      (fun j => hc ⟨(v.out.bounds j).1.trans (v.out.bounds j).2.1,(v.out.bounds j).2.2⟩)
      s.guardSize _ j
    have ok := v.upper
    unfold Compare at ok
    simpa only [← ones_eq s, ← hu, pack_scale,scores_eq] using ok

def lhs {m n p s} {r : Rows n (RightRow p s.d s.base)} (rs : Rows m (CheckedRow s r)) : IBoxes m n :=
  fun i k => (rs.atFin i).lhs.atFin k

def rhs {n p d b} (r : Rows n (RightRow p d b)) : IBoxes n p := fun k j => (r.atFin k).atFin j

def out {m n p s} {r : Rows n (RightRow p s.d s.base)} (rs : Rows m (CheckedRow s r)) : IBoxes m p :=
  fun i j => (rs.atFin i).out.atFin j

theorem valid_left {m n p} (s : Config n p) (r : Rows n (RightRow p s.d s.base))
    (rows : Rows m (CheckedRow s r)) (d : ℕ) : Valid (scaledBoxes (lhs rows) d) :=
  fun i k => PackedInterval.model_valid ((rows.atFin i).lhs.bounds k).2.1 d

theorem valid_right {n p d b} (r : Rows n (RightRow p d b)) (scale : ℕ) : Valid (scaledBoxes (rhs r) scale) :=
  fun k j => PackedInterval.model_valid ((r.atFin k).bounds j).2.1 scale

theorem enclosed {m n p} (s : Config n p) (lim : Limits s) (r : Rows n (RightRow p s.d s.base))
    (rows : Rows m (CheckedRow s r)) {da db : ℕ} (ha : 0 < da) (hb : 0 < db)
    (X : Family (scaledBoxes (lhs rows) da)) (Y : Family (scaledBoxes (rhs r) db)) :
    Encloses (scaledBoxes (out rows) (da*db)) (X.val*Y.val) := by
  apply SeparableProduct.scaled_enclosed _ _ _ _ _ ha hb (fun i k => ((rows.atFin i).lhs.bounds k).2.1)
    (fun k j => ((r.atFin k).bounds j).2.1) _ _ X Y
  · intro i j; exact (rows_le s lim r (rows.atFin i) j).1
  · intro i j; exact (rows_le s lim r (rows.atFin i) j).2

end Intval2Lean.PackedSeparable
