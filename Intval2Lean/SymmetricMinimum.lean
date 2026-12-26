import Intval2Lean.MinimizeEigen
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sublists

/-!
Minimum endpoint certificates for arbitrary real symmetric interval matrices.
The off-diagonal boxes stay fixed. Only one endpoint per diagonal is eligible.
-/
namespace Intval2Lean.Indexed.Minimize

variable {n : ℕ}

def full (d : Diag n) (e : Boxes n n) : Boxes n n :=
  fun i j => if i = j then d i else e i j

/-- Store the strict upper triangle once, even for dense input. -/
def mirror (e : Fin n → Fin n → Box) : Boxes n n :=
  fun i j => if i < j then e i j else e j i

private def minorant (s : Boxes n n) : Rats n n := fun i j =>
  if i = j then (s i i).lo - ∑ r ∈ Finset.univ.erase i, ((s i r).hi - (s i r).lo) / 2
  else ((s i j).lo + (s i j).hi) / 2

private abbrev Column (n : ℕ) := ℚ × (Fin n → ℚ)

/-- If the entire diagonal vanishes, try the direction eᵢ + eⱼ. -/
private def direction (a : Rats n n) : Column n :=
  let indices := List.finRange n
  match indices.find? (fun i => decide (a i i ≠ 0)) with
  | some i => (a i i, fun r => a i r)
  | none =>
    match indices.findSome? (fun i =>
        (indices.find? (fun j => decide (a i j ≠ 0))).map (fun j => (i,j))) with
    | some (i,j) => (2 * a i j, fun r => a i r + a j r)
    | none => (0, fun _ => 0)

private def eliminate : ℕ → Rats n n → List (Column n)
  | 0, _ => []
  | k+1, a =>
    let v := direction a
    if v.1 = 0 then [] else
      let w := fun i => v.2 i / v.1
      (v.1,w) :: eliminate k (fun i j => a i j - v.2 i * w j)

/-- Reconstruct the factor from the boxes. Its residual is checked independently. -/
def symmetricFactor (s : Boxes n n) : SparseFactor n :=
  let cols := eliminate n (minorant s)
  let col := fun k : Fin n => cols.getD k.val (0, fun _ => 0)
  { support := fun _ => Finset.univ
    value := fun i k => (col k).2 i
    pivots := fun k => (col k).1 }

abbrev FullCheck (a : Boxes n n) (upper : Bool) (q : ℚ) :=
  let s := shiftedBox a (fun i j => if i=j then ⟨1,1⟩ else ⟨0,0⟩) q upper
  let f := symmetricFactor s
  (Finset.univ.filter (fun i => f.pivots i < 0)).card ≤ (if upper then n-1 else 0) ∧
    f.Check s

theorem fullBound {a : Boxes n n} {upper : Bool} {q : ℚ}
    (hn : 0 < n) (ok : FullCheck a upper q)
    (A : SymmetricFamily a) : FirstBound A.val upper q :=
  certify upper q hn _ ok.2 ok.1 A

/-- A cache key can only suggest which theorem to try. -/
theorem reuseFull {a b : Boxes n n} {upper : Bool} {q : ℚ}
    (eq : ∀ i j, decide (a i j = b i j) = true)
    (ok : FullCheck a upper q) : FullCheck b upper q := by
  have hit : a = b := Matrix.ext (fun i j => of_decide_eq_true (eq i j))
  rw [← hit]
  exact ok

structure SymmetricProblem (n : ℕ) where
  prior : Diag n
  original : Diag n
  edges : Boxes n n
  upper : Bool
  threshold : ℚ

namespace SymmetricProblem
variable (p : SymmetricProblem n)

def input := full p.original p.edges

def cover (keep : Finset (Fin n)) :=
  full (covered p.prior p.original p.upper keep) p.edges

abbrev Pass (keep : Finset (Fin n)) := FullCheck (p.cover keep) p.upper p.threshold

def active : Finset (Fin n) :=
  Finset.univ.filter (fun i => covered p.prior p.original p.upper Finset.univ i ≠ p.prior i)

private theorem cover_inter (s : Finset (Fin n)) : p.cover (s ∩ p.active) = p.cover s := by
  apply Matrix.ext
  intro i j
  by_cases hi : i ∈ s
  · by_cases h : i ∈ p.active
    · simp [cover, full, covered, hi, h]
    · have same : covered p.prior p.original p.upper Finset.univ i = p.prior i := by
        simpa [active] using h
      simp only [covered, Finset.mem_univ, if_true] at same
      simp [cover, full, covered, hi, h, same]
  · simp [cover, full, covered, hi]

/-- Optional pure Lean search. Checking a supplied candidate does not trust this search. -/
def search : Option (Finset (Fin n)) :=
  let sites := (List.finRange n).filter (· ∈ p.active)
  (List.range (sites.length + 1)).findSome? fun k =>
    -- Use lexicographic order for ties, as in the Julia planner.
    (sites.sublistsLen k).reverse.findSome? fun xs =>
      if p.Pass xs.toFinset then some xs.toFinset else none

abbrev Tight (k : ℕ) :=
  ∀ j : Fin k, ∀ s ∈ p.active.powersetCard j.val, ¬p.Pass s

theorem minimum (keep : Finset (Fin n)) (k : ℕ) (cost : keep.card = k)
    (tight : p.Tight k) (s : Finset (Fin n)) (hs : p.Pass s) : keep.card ≤ s.card := by
  by_contra! lt
  have small : (s ∩ p.active).card < keep.card :=
    (Finset.card_le_card Finset.inter_subset_left).trans_lt lt
  rw [cost] at small
  apply tight ⟨_, small⟩ (s ∩ p.active)
    (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩)
  unfold Pass
  rw [cover_inter]
  exact hs

structure Certified (keep : Finset (Fin n)) (k : ℕ) : Prop where
  valid : Valid p.original
  prior_ok : Fits p.original p.prior
  cost : keep.card = k
  pass : p.Pass keep
  minimum : ∀ s : Finset (Fin n), p.Pass s → keep.card ≤ s.card
  inhabited : Nonempty (SymmetricFamily p.input)
  uniform : ∀ A : SymmetricFamily (p.cover keep), FirstBound A.val p.upper p.threshold
  bound : ∀ A : SymmetricFamily p.input, FirstBound A.val p.upper p.threshold
  concrete : FirstBound (representative p.input) p.upper p.threshold

theorem bind (keep : Finset (Fin n)) (k : ℕ)
    (valid : Valid p.original) (prior_ok : Fits p.original p.prior)
    (cost : keep.card = k) (tight : p.Tight k)
    (inh : ∀ i j, max (p.input i j).lo (p.input j i).lo ≤ (p.input i j).hi)
    (hn : 0 < n) (pass : p.Pass keep) : p.Certified keep k := by
  have uniform := fullBound hn pass
  have bound : ∀ A : SymmetricFamily p.input, FirstBound A.val p.upper p.threshold := by
    intro A
    refine uniform ⟨A.val, ?_, A.property.2⟩
    intro i j
    have h := A.property.1 i j
    by_cases eq : i = j
    · subst j
      simp only [input, cover, full, if_true, Box.Holds] at h ⊢
      have lo : ((p.prior i).lo : ℝ) ≤ A.val i i :=
        le_trans (by exact_mod_cast (prior_ok i).1) h.1
      have hi : A.val i i ≤ ((p.prior i).hi : ℝ) :=
        le_trans h.2 (by exact_mod_cast (prior_ok i).2)
      unfold covered
      split
      · split
        · exact ⟨lo, h.2⟩
        · exact ⟨h.1, hi⟩
      · exact ⟨lo, hi⟩
    · simpa only [input, cover, full, if_neg eq] using h
  exact ⟨valid,prior_ok,cost,pass,p.minimum keep k cost tight,
    inhabited_family _ inh,uniform,bound,bound (checkedMember p.input inh)⟩

end SymmetricProblem

#intval2lean_check fullBound
#intval2lean_check reuseFull
#intval2lean_check SymmetricProblem.minimum
#intval2lean_check SymmetricProblem.bind
end Intval2Lean.Indexed.Minimize
