import Intval2Lean.Matrix

namespace Intval2Lean.Panels
variable {m n p q : ℕ}

def cols (B : Boxes n p) (D : Boxes n q) : Boxes n (p+q) :=
  fun i => Fin.append (B i) (D i)
def rows (A : Boxes p n) (D : Boxes q n) : Boxes (p+q) n :=
  fun i j => Fin.append (fun k => A k j) (fun k => D k j) i

theorem horizontal {A : Boxes m n} {B : Boxes n p} {D : Boxes n q}
    {C : Boxes m p} {F : Boxes m q}
    (l : ∀ X : Family A, ∀ Y : Family B, Encloses C (X.val * Y.val))
    (r : ∀ X : Family A, ∀ Y : Family D, Encloses F (X.val * Y.val))
    (X : Family A) (Y : Family (cols B D)) : Encloses (cols C F) (X.val * Y.val) := by
  have h₁ : Encloses B (fun i j => Y.val i (Fin.castAdd q j)) := fun i j => by
    simpa [cols] using Y.property i (Fin.castAdd q j)
  have h₂ : Encloses D (fun i j => Y.val i (Fin.natAdd p j)) := fun i j => by
    simpa [cols] using Y.property i (Fin.natAdd p j)
  intro i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [cols, Fin.append_left]; exact l X ⟨_,h₁⟩ i k
  · simp only [cols, Fin.append_right]; exact r X ⟨_,h₂⟩ i k

theorem vertical {B : Boxes n m} {A : Boxes p n} {D : Boxes q n}
    {C : Boxes p m} {F : Boxes q m}
    (l : ∀ X : Family A, ∀ Y : Family B, Encloses C (X.val * Y.val))
    (r : ∀ X : Family D, ∀ Y : Family B, Encloses F (X.val * Y.val))
    (X : Family (rows A D)) (Y : Family B) : Encloses (rows C F) (X.val * Y.val) := by
  have h₁ : Encloses A (fun i j => X.val (Fin.castAdd q i) j) := fun i j => by
    simpa [rows] using X.property (Fin.castAdd q i) j
  have h₂ : Encloses D (fun i j => X.val (Fin.natAdd p i) j) := fun i j => by
    simpa [rows] using X.property (Fin.natAdd p i) j
  intro i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp only [rows, Fin.append_left]; exact l ⟨_,h₁⟩ Y k j
  · simp only [rows, Fin.append_right]; exact r ⟨_,h₂⟩ Y k j

theorem same {a b : Boxes m n} (h : ∀ i j, (a i j).lo = (b i j).lo ∧ (a i j).hi = (b i j).hi) :
    a = b := by
  ext i j
  have eq := h i j
  revert eq
  cases a i j; cases b i j; simp

theorem rows_valid {A : Boxes p n} {D : Boxes q n} (a : Valid A) (b : Valid D) :
    Valid (rows A D) := by
  intro i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simpa [rows] using a k j
  · simpa [rows] using b k j

theorem cols_valid {A : Boxes n p} {D : Boxes n q} (a : Valid A) (b : Valid D) :
    Valid (cols A D) := by
  intro i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simpa [cols] using a i k
  · simpa [cols] using b i k
end Intval2Lean.Panels
