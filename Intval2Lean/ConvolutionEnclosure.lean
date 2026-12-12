import Intval2Lean.ChannelBounds
import Mathlib.Logic.Equiv.Fin.Basic

namespace Intval2Lean.ConvolutionEnclosure
open PackedInterval RadixProduct PackedSeparable SeparableProduct

/-- The interleaved right-hand factor and four shared lists of precomputed
scores. Each list is tied to the endpoint rows by one kernel-checked identity. -/
structure Bank (G k p : ℕ) (d base : ℤ) where
  blocks : Rows G (RightRow (p*k) d base)
  words : Channel → Rows G ℤ
  correct : ∀ t, (words t).data = blocks.data.map (score (partner t))

def Bank.append {G₁ G₂ k p d base} (a : Bank G₁ k p d base) (b : Bank G₂ k p d base) :
    Bank (G₁+G₂) k p d base where
  blocks := appendRows a.blocks b.blocks
  words t := appendRows (a.words t) (b.words t)
  correct t := by simp [appendRows,a.correct,b.correct]

theorem Bank.word_at {G k p d base} (b : Bank G k p d base) (t : Channel) (g : Fin G) :
    (b.words t).atFin g = score (partner t) (b.blocks.atFin g) := by
  have h := b.correct t
  rw [← (b.words t).collect,← b.blocks.collect,List.map_ofFn] at h
  exact congrFun (List.ofFn_inj.mp h) g

def rhs {G k p d base} (b : Rows G (RightRow (p*k) d base)) : IBoxes (G*k) p :=
  fun i j => (b.atFin i.divNat).atFin (finProdFinEquiv (j,i.modNat.rev))

def entry {G k p a d base} (left : RightRow (G*k) a base)
    (right : Rows G (RightRow (p*k) d base)) (t : Channel) (j : Fin p) : ℤ :=
  ∑ g, ∑ i : Fin k, coeff t (left.atFin (finProdFinEquiv (g,i))) *
    coeff (partner t) ((right.atFin g).atFin (finProdFinEquiv (j,i.rev)))

theorem entry_sum {G k p a d base} (x : RightRow (G*k) a base)
    (b : Rows G (RightRow (p*k) d base)) (t : Channel) (j : Fin p) :
    entry x b t j = ∑ i, coeff t (x.atFin i)*coeff (partner t) (rhs b i j) := by
  rw [← finProdFinEquiv.sum_comp (fun i : Fin (G*k) => coeff t (x.atFin i)*coeff (partner t) (rhs b i j)),
      Fintype.sum_prod_type]
  unfold entry
  apply Finset.sum_congr rfl; intro g _
  apply Finset.sum_congr rfl; intro i _
  have h := finProdFinEquiv.symm_apply_apply (g,i)
  change ((finProdFinEquiv (g,i)).divNat,(finProdFinEquiv (g,i)).modNat) = (g,i) at h
  have hg : (finProdFinEquiv (g,i)).divNat = g := congrArg Prod.fst h
  have hi : (finProdFinEquiv (g,i)).modNat = i := congrArg Prod.snd h
  simp only [rhs,hg,hi]

/-- Row evidence is independent of the method used to verify each integer
product. Only four identities, two packed comparisons and input data are needed. -/
structure Row {G k p d base} (s : Config (G*k) p) (a : ℤ)
    (b : Rows G (RightRow (p*k) d base)) where
  left : RightRow (G*k) a base
  output : ScoredRow p s.c s.base
  z : Channel → ℤ
  identified : ∀ t, z t = pack s.base (entry left b t)
  lower : Compare s (4*output.scores.1) (low z)
  upper : Compare s (high z) (4*output.scores.2)

def lhs {m G k p d base s a} {b : Rows G (RightRow (p*k) d base)}
    (r : Rows m (Row s a b)) : IBoxes m (G*k) := fun i t => (r.atFin i).left.atFin t

def out {m G k p d base s a} {b : Rows G (RightRow (p*k) d base)}
    (r : Rows m (Row s a b)) : IBoxes m p := fun i j => (r.atFin i).output.atFin j

private theorem coeff_bound {cap t} (x : Ends) (hx : -cap ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ cap) :
    |coeff t x| ≤ 2*cap := by
  have l := abs_le.mpr ⟨hx.1,hx.2.1.trans hx.2.2⟩
  have h := abs_le.mpr ⟨hx.1.trans hx.2.1,hx.2.2⟩
  have := abs_nonneg x.1; have := abs_nonneg x.2
  cases t <;> simp only [coeff,zm,zd,ze,zr,abs_le] <;> omega

private theorem e_bound {G k p d base a} (l : RightRow (G*k) a base) (b : Rows G (RightRow (p*k) d base))
    (t : Channel) (j : Fin p) : |entry l b t j| ≤ (G*k:ℕ)*(4*a*d) := by
  rw [entry_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  calc
    _ ≤ ∑ _i : Fin (G*k), 4*a*d := by
      apply Finset.sum_le_sum; intro i _
      rw [abs_mul]
      have lb := coeff_bound (t:=t) _ (l.bounds i)
      have rb := coeff_bound (t:=partner t) _ ((b.atFin i.divNat).bounds (finProdFinEquiv (j,i.modNat.rev)))
      change |coeff t (l.atFin i)| * |coeff (partner t) _| ≤ 4*a*d
      calc
        _ ≤ (2*a)*(2*d) := mul_le_mul lb rb (abs_nonneg _) (le_trans (abs_nonneg _) lb)
        _ = _ := by ring
    _ = _ := by simp

private theorem row_le {G k p base} (s : Config (G*k) p) (lim : Limits s)
    (b : Rows G (RightRow (p*k) s.d base)) (v : Row s s.a b) (j : Fin p) :
    4*(v.output.atFin j).1 ≤ low (fun t => entry v.left b t j) ∧
    high (fun t => entry v.left b t j) ≤ 4*(v.output.atFin j).2 := by
  let f t := entry v.left b t
  have hl : low v.z = pack s.base (fun j => low (fun t => f t j)) := by
    simp [low,v.identified,← pack_add,← pack_sub,f]
  have hu : high v.z = pack s.base (fun j => high (fun t => f t j)) := by
    simp [high,v.identified,← pack_add,f]
  have hc {x : ℤ} (h : -s.c ≤ x ∧ x ≤ s.c) : |4*x| ≤ s.M := by
    rw [abs_le]; have := lim.output; omega
  have bounded j : |low (fun t => f t j)| ≤ s.M ∧ |high (fun t => f t j)| ≤ s.M := by
    have hm := abs_le.mp (e_bound v.left b .mid j)
    have hd := abs_le.mp (e_bound v.left b .magDiff j)
    have he := abs_le.mp (e_bound v.left b .magSum j)
    have hr := abs_le.mp (e_bound v.left b .rad j)
    have := lim.form
    dsimp only [low,high,f]; rw [abs_le,abs_le]; omega
  constructor
  · apply compare_ok s.w s.M (fun j => 4*(v.output.atFin j).1) (fun j => low (fun t => f t j))
      (fun j => hc ⟨(v.output.bounds j).1,(v.output.bounds j).2.1.trans (v.output.bounds j).2.2⟩)
      (fun j => (bounded j).1) s.guardSize _ j
    have h := v.lower
    unfold Compare at h
    simpa only [← ones_eq s, ← hl, pack_scale,scores_eq] using h
  · apply compare_ok s.w s.M (fun j => high (fun t => f t j)) (fun j => 4*(v.output.atFin j).2)
      (fun j => (bounded j).2)
      (fun j => hc ⟨(v.output.bounds j).1.trans (v.output.bounds j).2.1,(v.output.bounds j).2.2⟩)
      s.guardSize _ j
    have h := v.upper
    unfold Compare at h
    simpa only [← ones_eq s, ← hu, pack_scale,scores_eq] using h

theorem valid_left {m G k p base} (s : Config (G*k) p) (b : Rows G (RightRow (p*k) s.d base))
    (r : Rows m (Row s s.a b)) (da : ℕ) : Valid (scaledBoxes (lhs r) da) :=
  fun i j => model_valid ((r.atFin i).left.bounds j).2.1 da

theorem valid_right {G k p d base} (b : Rows G (RightRow (p*k) d base)) (db : ℕ) :
    Valid (scaledBoxes (rhs b) db) :=
  fun i j => model_valid ((b.atFin i.divNat).bounds (finProdFinEquiv (j,i.modNat.rev))).2.1 db

theorem enclosed {m G k p base} (s : Config (G*k) p) (lim : Limits s)
    (b : Rows G (RightRow (p*k) s.d base)) (r : Rows m (Row s s.a b)) {da db : ℕ}
    (ha : 0 < da) (hb : 0 < db)
    (X : Family (scaledBoxes (lhs r) da)) (Y : Family (scaledBoxes (rhs b) db)) :
    Encloses (scaledBoxes (out r) (da*db)) (X.val*Y.val) := by
  apply scaled_enclosed _ _ _ _ _ ha hb (fun i t => ((r.atFin i).left.bounds t).2.1)
    (fun i j => ((b.atFin i.divNat).bounds (finProdFinEquiv (j,i.modNat.rev))).2.1) _ _ X Y
  · intro i j
    simpa only [low,entry_sum, coeff,partner, centerZ,radiusZ,Matrix.add_apply,Matrix.mul_apply,
      Matrix.map,Matrix.of_apply,lhs,rhs,out] using (row_le s lim b (r.atFin i) j).1
  · intro i j
    simpa only [high,entry_sum, coeff,partner, centerZ,radiusZ,Matrix.add_apply,Matrix.mul_apply,
      Matrix.map,Matrix.of_apply,lhs,rhs,out] using (row_le s lim b (r.atFin i) j).2

end Intval2Lean.ConvolutionEnclosure
