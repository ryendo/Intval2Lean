import Intval2Lean.ConvolutionKernel

/-!
The producer supplies only the packed endpoints. A row check reconstructs all
four products in the kernel. Its result is a conventional ConvolutionEnclosure.Row
so there is no new real-arithmetic assumption.
-/
namespace Intval2Lean.Fused
open RadixProduct PackedInterval PackedSeparable ConvolutionEnclosure
noncomputable section

/-- Turn a single decision into a list of dependent witnesses, in order. -/
def collect {α β : Type} (f : α → Bool) (make : ∀ x, f x = true → β)
    (xs : List α) (h : xs.all f = true) : Rows xs.length β :=
  ⟨xs.attach.map (fun x => make x.val (List.all_eq_true.mp h x.val x.property)),
    by rw [List.length_map,List.length_attach]⟩

abbrev Pair := ℕ × ℕ
abbrev Raw := Pair × Pair

def fits {n p} (s : Config n p) (x : Pair) : Bool :=
  decide (x.1 < (2^(s.w+1))^p ∧ x.2 < (2^(s.w+1))^p)

def right {n p} {s : Config n p} (e : Bulk.Layout s s.c) (x : Pair)
    (h : fits s x = true) : RightRow p s.c s.base :=
  Bulk.right e x.1 x.2 _ _ (of_decide_eq_true h).1 (of_decide_eq_true h).2 rfl rfl

def output {n p} {s : Config n p} (e : Bulk.Layout s s.c) (x : Pair)
    (h : fits s x = true) : ScoredRow p s.c s.base :=
  Bulk.scored e x.1 x.2 _ (of_decide_eq_true h).1 (of_decide_eq_true h).2 rfl

def bank {G k p d base} (rows : Rows G (RightRow (p*k) d base)) : Bank G k p d base where
  blocks := rows
  words t := ⟨rows.data.map (score (partner t)), by rw [List.length_map,rows.size_eq]⟩
  correct _ := rfl

variable {G k p w : ℕ} {a d : ℤ}
  (r : ConvolutionCertificate.Constants G k p w a d) (b : Bank G k p d (2^w))

def source (l : RightRow (G*k) a (2^w)) (t : Channel) : ℕ :=
  (score t l + r.A*r.wholeOne).toNat

/-- Bias each digit once. The signed-to-natural conversion is exact for *every*
row and channel, including negative endpoints and zero-width intervals. -/
theorem source_eq (l : RightRow (G*k) a (2^w)) (t : Channel) :
    (source r l t : ℤ) = score t l + r.A*r.wholeOne := by
  apply Int.toNat_of_nonneg
  rw [score_eq, r.whole_eq, ← pack_scale, ← pack_add]
  apply Finset.sum_nonneg
  intro i _
  have h := (abs_le.mp ((ConvolutionInputs.coeff_abs t _ (l.bounds i)).trans r.left)).1
  exact mul_nonneg (by dsimp only; rw [mul_one]; omega) (by positivity)

/-- The signed table and its shared correction determine the residues uniquely. -/
def residues : ConvolutionNatural.Bank r b :=
  let M : ℕ := (2^w)^(p*k)
  let group : ConvolutionNatural.Group M b := {
    words := fun t => ⟨(b.words t).data.map (fun z => (z % (M:ℤ)).toNat),
      by rw [List.length_map,(b.words t).size_eq]⟩
    sums := fun t => (b.words t).data.sum
    checked := fun _ => rfl
    summed := fun _ => rfl }
  group.toBank r (fun t =>
    ((r.H*r.longOne - (r.A*r.smallOne)*group.sums t) % (((2:ℤ)^w)^(p*k))).toNat)
    (fun _ => Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)))

def value (nat : Bool) (l : RightRow (G*k) a (2^w)) (t : Channel) : ℤ :=
  let x := source r l t
  if nat then
    let tab := residues r b
    ConvolutionNatural.selected w k r.mask r.H r.outOne (tab.correction t)
      (ConvolutionKernel.natural (w*k) x (tab.words t).data)
  else
    ConvolutionProduct.selected w k r.mask r.H r.outOne r.longOne
      (ConvolutionKernel.signed (w*k) (r.A*r.smallOne) x (b.words t).data)

theorem value_eq (nat : Bool) (l : RightRow (G*k) a (2^w)) (t : Channel) :
    value r b nat l t = pack (((2:ℤ)^w)^k) (entry l b.blocks t) := by
  cases nat
  · apply ConvolutionKernel.identifySigned r b t l (source r l t)
    · rw [Int.beq'_eq]; exact source_eq r l t
    · rw [Int.beq'_eq]; rfl
  · apply ConvolutionKernel.identifyNatural r b (residues r b) t l (source r l t)
    · rw [Int.beq'_eq]; exact source_eq r l t
    · rw [Int.beq'_eq]; rfl

variable {s : Config (G*k) p} {u : Config 0 (G*k)}
  (ea : Bulk.Layout u u.c) (ec : Bulk.Layout s s.c)
  (radix : ConvolutionCertificate.Constants G k p (u.w+1) u.c s.d)
  (tab : Bank G k p s.d u.base) (nat : Bool)

def check (x : Raw) : Bool :=
  if h : fits u x.1 = true ∧ fits s x.2 = true then
    let z := value radix tab nat (right ea x.1 h.1)
    let c := output ec x.2 h.2
    decide (Compare s (4*c.scores.1) (low z) ∧ Compare s (high z) (4*c.scores.2))
  else false

/-- Soundness of the combined test. It consumes both submitted output words.
An unsuccessful check cannot produce a row witness. -/
def restore (base : ((u.base)^k) = s.base) (x : Raw)
    (ok : check ea ec radix tab nat x = true) : Row s u.c tab.blocks := by
  have h : fits u x.1 = true ∧ fits s x.2 = true := by
    by_contra hn
    simp only [check,dif_neg hn] at ok
    contradiction
  refine ⟨right ea x.1 h.1, output ec x.2 h.2,
    value radix tab nat (right ea x.1 h.1), ?_, ?_, ?_⟩
  · intro t
    rw [← base]
    exact value_eq radix tab nat _ t
  · unfold check at ok
    rw [dif_pos h] at ok
    exact (of_decide_eq_true ok).1
  · unfold check at ok
    rw [dif_pos h] at ok
    exact (of_decide_eq_true ok).2

end
end Intval2Lean.Fused
