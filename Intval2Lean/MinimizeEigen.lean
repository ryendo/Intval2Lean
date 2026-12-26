import Intval2Lean.SparseInertia
import Mathlib.Data.List.GetD

/-!
One-sided bounds for the first eigenvalue of a real symmetric tridiagonal matrix.
An untrusted planner chooses which diagonal endpoints to keep. The kernel checks
both the resulting interval family and the cost of the chosen Sturm certificate.
-/
namespace Intval2Lean.Indexed.Minimize

variable {n : ℕ}
abbrev Diag (n : ℕ) := Fin n → Box
abbrev Edges (n : ℕ) := Fin n → ℚ

/-- The edge at i joins i to i+1. The last entry is zero padding. -/
def band (d : Diag n) (e : Edges n) : Boxes n n := fun i j =>
  if i = j then d i
  else if i.val+1 = j.val then ⟨e i, e i⟩
  else if j.val+1 = i.val then ⟨e j, e j⟩ else ⟨0,0⟩

abbrev Valid (d : Diag n) := ∀ i, (d i).lo ≤ (d i).hi
abbrev Fits (d cover : Diag n) :=
  ∀ i, (cover i).lo ≤ (d i).lo ∧ (d i).hi ≤ (cover i).hi

def covered (prior d : Diag n) (upper : Bool) (keep : Finset (Fin n)) : Diag n :=
  fun i => if i ∈ keep then
    if upper then ⟨(prior i).lo, (d i).hi⟩ else ⟨(d i).lo, (prior i).hi⟩
  else prior i

/-- A candidate identified by any external key must pass the same inclusion test. -/
theorem transfer {d cover : Diag n} {e : Edges n} {P : Reals n n → Prop}
    (cert : ∀ A : SymmetricFamily (band cover e), P A.val)
    (ok : Fits d cover) (A : SymmetricFamily (band d e)) : P A.val := by
  refine cert ⟨A.val, ?_, A.property.2⟩
  intro i j
  have h := A.property.1 i j
  by_cases eq : i = j
  · subst j
    simp only [band, if_true, Box.Holds] at h ⊢
    exact ⟨le_trans (by exact_mod_cast (ok i).1) h.1,
      le_trans h.2 (by exact_mod_cast (ok i).2)⟩
  · simpa only [band, if_neg eq] using h

/-- One-sided counterpart of RankedEigenvalue, with multiplicities. -/
def FirstBound (A : Reals n n) (upper : Bool) (q : ℚ) : Prop :=
  ∃ v : Fin n → ℝ, Monotone v ∧
    (∀ t : ℝ, (A - t • (1 : Reals n n)).det = ∏ i, (v i - t)) ∧
    ∃ i : Fin n, i.val = 0 ∧ (if upper then v i ≤ (q:ℝ) else (q:ℝ) ≤ v i)

theorem certify {p : Boxes n n} (upper : Bool) (q : ℚ) (hn : 0 < n)
    (f : SparseFactor n)
    (ok : f.Check (shiftedBox p (fun i j => if i=j then ⟨1,1⟩ else ⟨0,0⟩) q upper))
    (count : (Finset.univ.filter (fun i => f.pivots i < 0)).card ≤ if upper then n-1 else 0)
    (A : SymmetricFamily p) : FirstBound A.val upper q := by
  obtain ⟨v,mono,det,lo,hi⟩ := ordered_pencil A.property.2 Matrix.PosDef.one
  refine ⟨v,mono,fun t => by simpa using det t,⟨0,hn⟩,rfl,?_⟩
  have mem := shift_mem A (identityFamily n) q upper
  cases upper
  · apply lo
    exact SparseFactor.count mem
      (A.property.2.sub ((identityFamily n).property.2.smul (IsSelfAdjoint.all (q:ℝ))))
      f 0 ok count
  · apply hi
    exact SparseFactor.count mem
      (((identityFamily n).property.2.smul (IsSelfAdjoint.all (q:ℝ))).sub A.property.2)
      f (n-1) ok count

/- The scalar test processes a suffix first. Bottom records a nonpositive
proper pivot (upper) or a failed PSD test (lower). A zero lower pivot can be
skipped if the connecting edge vanishes. -/
abbrev Pivot := WithBot ℚ

def step (upper : Bool) (a e : ℚ) (p : Pivot) : Pivot :=
  p.recBotCoe ⊥ fun x =>
    if 0 < x then ↑(a - e^2/x)
    else if upper = false ∧ x = 0 ∧ e = 0 then ↑a else ⊥

private theorem step_mono (u : Bool) (a e : ℚ) : Monotone (step u a e) := by
  intro x y h
  cases x using WithBot.recBotCoe with
  | bot => simp [step]
  | coe x =>
    cases y using WithBot.recBotCoe with
    | bot => simp at h
    | coe y =>
      have xy : x ≤ y := WithBot.coe_le_coe.mp h
      by_cases hx : 0 < x
      · have hy := hx.trans_le xy
        simp only [step, WithBot.recBotCoe_coe, if_pos hx, if_pos hy, WithBot.coe_le_coe]
        exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg e) hx xy) a
      by_cases hz : u = false ∧ x = 0 ∧ e = 0
      · obtain ⟨rfl,rfl,rfl⟩ := hz
        rcases xy.eq_or_lt with rfl | hy
        · exact le_rfl
        · simp only [step, WithBot.recBotCoe_coe, if_pos hy]
          simp
      · simp [step, hx, hz]

def endpoint (u : Bool) (d : Box) : ℚ := if u then d.hi else d.lo

-- Rebuild bidiagonal factors from the selected endpoints. Even for a bad
-- pivot this merely proposes a witness. The residual is always checked.
private def chainPivot (d e : Fin n → ℚ) : ℕ → ℚ
  | 0 => if h : 0 < n then d ⟨0,h⟩ else 0
  | j+1 => if h : j+1 < n then d ⟨j+1,h⟩ - e ⟨j,by omega⟩ ^ 2 / chainPivot d e j else 0

def chainFactor (d : Diag n) (e : Edges n) (upper : Bool) (q : ℚ) : SparseFactor n :=
  let a := fun i => if upper then q - (d i).hi else (d i).lo - q
  let pivot := chainPivot a e
  { support := fun i => if i.val = 0 then {i} else {i, ⟨i.val-1,by omega⟩}
    value := fun i k => if i = k then 1 else (if upper then -e k else e k) / pivot k.val
    pivots := fun i => pivot i.val }

structure Problem (n : ℕ) where
  prior : Diag n
  original : Diag n
  edges : Edges n
  upper : Bool
  threshold : ℚ

namespace Problem
variable (p : Problem n)

def advance (i : Fin n) (pin : Bool) (x : Pivot) : Pivot :=
  step p.upper (endpoint p.upper (if pin then p.original i else p.prior i) - p.threshold)
    (if i.val+1 < n then p.edges i else 0) x

def trial (s : Finset (Fin n)) : List (Fin n) → Pivot
  | [] => ↑(1:ℚ)
  | i :: is => p.advance i (decide (i ∈ s)) (trial s is)

abbrev Better (u : Bool) (x y : Pivot) :=
  (u = true → x ≤ y) ∧ (u = false → y ≤ x)

abbrev Pass (s : Finset (Fin n)) :=
  Better p.upper (p.trial s (List.finRange n)) (↑(0:ℚ))

def choose (u : Bool) (x y : Pivot) : Pivot := if u then min x y else max x y

/-- Entry k dominates all choices using at most k pins on the same suffix. -/
def table (cap : ℕ) : List (Fin n) → List Pivot
  | [] => List.replicate (cap+1) (↑(1:ℚ))
  | i :: is =>
    let tail := table cap is
    List.ofFn fun k : Fin (cap+1) =>
      let free := p.advance i false (tail.getD k.val ⊥)
      if k.val = 0 then free else
        choose p.upper free (p.advance i true (tail.getD (k.val-1) ⊥))

-- A Lean-only planner for small inputs. Recompute the remaining suffix
-- during backtracking so that the search needs no external parent table.
private def recover : List (Fin n) → ℕ → Finset (Fin n)
  | [], _ => ∅
  | _ :: _, 0 => ∅
  | i :: is, k+1 =>
    let t := p.table (k+1) is
    let free := p.advance i false (t.getD (k+1) ⊥)
    let fixed := p.advance i true (t.getD k ⊥)
    if choose p.upper free fixed = free then recover is (k+1)
    else insert i (recover is k)

/-- A proposed minimum-cost mask. Certification below checks the proposal
independently, including its cardinality. -/
def search : Option (Finset (Fin n)) :=
  let sites := List.finRange n
  let t := p.table n sites
  let cap := (List.range (n+1)).find? fun k =>
    decide (Better p.upper (t.getD k ⊥) (↑(0:ℚ)))
  cap.map (p.recover sites)

private theorem advance_better {x y : Pivot} (h : Better p.upper x y)
    (i : Fin n) (b : Bool) : Better p.upper (p.advance i b x) (p.advance i b y) :=
  ⟨fun u => step_mono _ _ _ (h.1 u), fun u => step_mono _ _ _ (h.2 u)⟩

private theorem dominates (s : Finset (Fin n)) (cap : ℕ) (is : List (Fin n))
    (k : ℕ) (hk : k ≤ cap) (hs : (is.filter (· ∈ s)).length ≤ k) :
    Better p.upper ((p.table cap is).getD k ⊥) (p.trial s is) := by
  induction is generalizing k with
  | nil =>
    rw [table, trial, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  | cons i is ih =>
    rw [table, trial]
    dsimp only
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    dsimp only
    by_cases h : i ∈ s
    · simp [h] at hs
      have pos : k ≠ 0 := by omega
      have t := p.advance_better (ih (k-1) (by omega) (by omega)) i true
      simp only [if_neg pos, h, decide_true, choose]
      constructor
      · intro u; rw [if_pos u]; exact (min_le_right ..).trans (t.1 u)
      · intro u; simp only [u, Bool.false_eq_true, if_false]; exact (t.2 u).trans (le_max_right ..)
    · simp [h] at hs
      have t := p.advance_better (ih k hk hs) i false
      simp only [h, decide_false]
      split
      · exact t
      · unfold choose
        constructor
        · intro u; rw [if_pos u]; exact (min_le_left ..).trans (t.1 u)
        · intro u; simp only [u, Bool.false_eq_true, if_false]; exact (t.2 u).trans (le_max_left ..)

abbrev Possible (cap : ℕ) :=
  Better p.upper ((p.table cap (List.finRange n)).getD cap ⊥) (↑(0:ℚ))

/-- The only cost claim is minimality among the endpoint-pinning Sturm tests
specified here. The mathematical eigenvalue guarantee is checked separately. -/
theorem minimum (keep : Finset (Fin n)) (k : ℕ) (cost : keep.card = k) (ok : p.Pass keep)
    (tight : k = 0 ∨ ¬p.Possible (k-1)) :
    p.Pass keep ∧ ∀ s : Finset (Fin n), p.Pass s → keep.card ≤ s.card := by
  refine ⟨ok, ?_⟩
  intro s hs
  by_contra! lt
  rcases tight with zero | tight
  · omega
  have card : ((List.finRange n).filter (· ∈ s)).length = s.card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    simp
  have h := p.dominates s (k-1) (List.finRange n) (k-1) le_rfl (by omega)
  exact tight ⟨fun u => (h.1 u).trans (hs.1 u), fun u => (hs.2 u).trans (h.2 u)⟩

def input := band p.original p.edges

def cover (keep : Finset (Fin n)) :=
  covered p.prior p.original p.upper keep

/-- The count claim and the spectral claim refer to the very same mask and inputs. -/
structure Certified (keep : Finset (Fin n)) (k : ℕ) : Prop where
  valid : Valid p.original
  prior_ok : Fits p.original p.prior
  cost : keep.card = k
  pass : p.Pass keep
  minimum : ∀ s : Finset (Fin n), p.Pass s → keep.card ≤ s.card
  inhabited : Nonempty (SymmetricFamily p.input)
  uniform : ∀ A : SymmetricFamily (band (p.cover keep) p.edges),
    FirstBound A.val p.upper p.threshold
  bound : ∀ A : SymmetricFamily p.input, FirstBound A.val p.upper p.threshold
  concrete : FirstBound (representative p.input) p.upper p.threshold

/-- Re-check the matrix, even if a hash or an external planner suggested the cache hit. -/
theorem bind (keep : Finset (Fin n)) (k : ℕ)
    (valid : Valid p.original) (prior_ok : Fits p.original p.prior)
    (cost : keep.card = k) (pass : p.Pass keep)
    (tight : k = 0 ∨ ¬p.Possible (k-1))
    (inh : ∀ i j, max (p.input i j).lo (p.input j i).lo ≤ (p.input i j).hi)
    (uniform : ∀ A : SymmetricFamily (band (p.cover keep) p.edges),
      FirstBound A.val p.upper p.threshold) :
    p.Certified keep k := by
  have fits : Fits p.original (p.cover keep) := by
    intro i
    obtain ⟨hl,hu⟩ := prior_ok i
    unfold cover covered
    split
    · split <;> simp [hl,hu]
    · exact ⟨hl,hu⟩
  have bound := transfer (P := fun M => FirstBound M p.upper p.threshold)
    (e := p.edges) uniform fits
  exact ⟨valid,prior_ok,cost,pass,(p.minimum keep k cost pass tight).2,
    inhabited_family _ inh,uniform,bound,bound (checkedMember p.input inh)⟩

/-- Supply a concrete problem and solve the remaining checks with
`decide +kernel`. This entry point covers scalar pivots. A coupled zero
pivot can instead use `bind` with an explicit sparse factor. -/
theorem checkChain (keep : Finset (Fin n)) (k : ℕ)
    (valid : Valid p.original) (prior_ok : Fits p.original p.prior)
    (cost : keep.card = k) (pass : p.Pass keep)
    (tight : k = 0 ∨ ¬p.Possible (k-1))
    (inh : ∀ i j, max (p.input i j).lo (p.input j i).lo ≤ (p.input i j).hi)
    (hn : 0 < n)
    (ok : (chainFactor (p.cover keep) p.edges p.upper p.threshold).Check
      (shiftedBox (band (p.cover keep) p.edges)
        (fun i j => if i=j then ⟨1,1⟩ else ⟨0,0⟩) p.threshold p.upper))
    (count : (Finset.univ.filter (fun i =>
      (chainFactor (p.cover keep) p.edges p.upper p.threshold).pivots i < 0)).card ≤
        if p.upper then n-1 else 0) : p.Certified keep k :=
  p.bind keep k valid prior_ok cost pass tight inh
    (certify p.upper p.threshold hn (chainFactor (p.cover keep) p.edges p.upper p.threshold)
      ok count)

end Problem

#intval2lean_check Problem.checkChain
#intval2lean_check Problem.bind
#intval2lean_check certify
#intval2lean_check transfer
end Intval2Lean.Indexed.Minimize
