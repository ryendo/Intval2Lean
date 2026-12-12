import Intval2Lean.CenterRadius

namespace Intval2Lean.DirectedGrid

/-- Two unsigned fixed-width numerators per cell in row-major order.
The common denominator allows the same representation for non-dyadic gaps. -/
structure Fields where
  payload : String
  digits : ℕ
  denominator : ℕ
  read : String → ℕ → ℕ → ℕ := CenterRadius.word

structure Gaps (m n : ℕ) where
  fraction : Fin m → Fin n → ℕ → ℕ × ℕ

private def Fields.entry (g : Fields) (index side : ℕ) : ℕ × ℕ :=
  (g.read g.payload ((2*index+side)*g.digits) g.digits,g.denominator)

def single {m n : ℕ} (g : Fields) : Gaps m n :=
  ⟨fun i j => g.entry (i.val*n+j.val)⟩

/-- Row groups can use different exact denominators and field widths. -/
def grouped (m n height : ℕ) (parts : Array Fields) : Gaps m n :=
  ⟨fun i j =>
    let g := parts[i.val / height]?.getD ⟨"",0,1,CenterRadius.word7⟩
    g.entry ((i.val % height)*n+j.val)⟩

def Gaps.get {m n} (g : Gaps m n) (i : Fin m) (j : Fin n) (side : ℕ) : ℚ :=
  let (num,den) := g.fraction i j side
  (num : ℚ) / den

theorem Gaps.nonneg {m n} (g : Gaps m n) (i : Fin m) (j : Fin n) (side : ℕ) :
    0 ≤ g.get i j side := by
  simp only [Gaps.get]
  positivity

/-- Reconstruct the original input after outward rounding. Clipping gives an
ordered subinterval for any two unsigned corrections and any valid grid box. -/
def inset {m n} (a : Boxes m n) (g : Gaps m n) : Boxes m n := fun i j =>
  let lo := min (a i j).hi ((a i j).lo + g.get i j 0)
  ⟨lo, max lo ((a i j).hi - g.get i j 1)⟩

theorem inset_valid {m n} (a : Boxes m n) (g : Gaps m n) : Valid (inset a g) :=
  fun _ _ => le_max_left ..

theorem promote {m n} {a : Boxes m n} {g : Gaps m n} (h : Valid a)
    {X : Reals m n} (hx : Encloses (inset a g) X) : Encloses a X := by
  intro i j
  have hl : (a i j).lo ≤ (inset a g i j).lo :=
    le_min (h i j) (le_add_of_nonneg_right (g.nonneg i j 0))
  have hu : (inset a g i j).hi ≤ (a i j).hi :=
    max_le (min_le_left ..) (sub_le_self _ (g.nonneg i j 1))
  obtain ⟨l,u⟩ := hx i j
  exact ⟨(by exact_mod_cast hl : ((a i j).lo : ℝ) ≤ ((inset a g i j).lo : ℝ)).trans l,
    u.trans (by exact_mod_cast hu : ((inset a g i j).hi : ℝ) ≤ (a i j).hi)⟩

/-- Reconstruct the two original output endpoints after inward rounding. -/
def outset {m n} (c : Boxes m n) (g : Gaps m n) : Boxes m n := fun i j =>
  ⟨(c i j).lo - g.get i j 0, (c i j).hi + g.get i j 1⟩

theorem extend {m n} {c : Boxes m n} (g : Gaps m n) {X : Reals m n} (hx : Encloses c X) :
    Encloses (outset c g) X := by
  intro i j
  have hl : (outset c g i j).lo ≤ (c i j).lo := sub_le_self _ (g.nonneg i j 0)
  have hu : (c i j).hi ≤ (outset c g i j).hi := le_add_of_nonneg_right (g.nonneg i j 1)
  obtain ⟨l,u⟩ := hx i j
  exact ⟨(by exact_mod_cast hl : ((outset c g i j).lo : ℝ) ≤ (c i j).lo).trans l,
    u.trans (by exact_mod_cast hu : ((c i j).hi : ℝ) ≤ (outset c g i j).hi)⟩

/-- Once the product of the outward input boxes is inside the inward output
box, the original real matrices satisfy the proposed unrounded bounds. -/
theorem enclosed {m n p} {a : Boxes m n} {b : Boxes n p} {c : Boxes m p}
    {ga : Gaps m n} {gb : Gaps n p} (gc : Gaps m p) (ha : Valid a) (hb : Valid b)
    (proof : ∀ X : Family a, ∀ Y : Family b, Encloses c (X.val * Y.val))
    (X : Family (inset a ga)) (Y : Family (inset b gb)) :
    Encloses (outset c gc) (X.val * Y.val) :=
  extend gc (proof ⟨X.val,promote ha X.property⟩ ⟨Y.val,promote hb Y.property⟩)

end Intval2Lean.DirectedGrid
