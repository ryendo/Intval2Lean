import Intval2Lean.RadixProduct
import Intval2Lean.LiteralDot
import Mathlib.Data.List.OfFn

namespace Intval2Lean.RadixProduct

/-- Each literal list is checked separately. Repeated rows can share the same declaration. -/
structure Rows (n : ℕ) (α : Type) where
  data : List α
  size_eq : data.length = n

def Rows.atFin {n α} (r : Rows n α) (i : Fin n) : α := r.data.get (i.cast r.size_eq.symm)

theorem Rows.collect {n α} (r : Rows n α) : List.ofFn r.atFin = r.data := by
  obtain ⟨xs,rfl⟩ := r
  exact List.ofFn_get xs

def horner (b : ℤ) : List ℤ → ℤ
  | [] => 0
  | x::xs => x + b*horner b xs

theorem pack_list_eq {n} (b : ℤ) (f : Fin n → ℤ) :
    pack b f = horner b (List.ofFn f) := by
  induction n with
  | zero => simp [pack,horner]
  | succ n ih => rw [pack_succ,List.ofFn_succ,horner,ih]

private theorem dot_list {n} (f g : Fin n → ℤ) : (∑ j, f j*g j) = dot (List.ofFn f) (List.ofFn g) := by
  induction n with
  | zero => simp [dot]
  | succ n ih => rw [Fin.sum_univ_succ,List.ofFn_succ,List.ofFn_succ,dot,ih]

structure Row (n : ℕ) (cap : ℤ) extends Rows n ℤ where
  bounded : data.all (fun x => decide (|x| ≤ cap)) = true

theorem Row.bound {n cap} (r : Row n cap) (i : Fin n) : |r.atFin i| ≤ cap := by
  have all := List.all_eq_true.mp r.bounded
  exact of_decide_eq_true (all _ (List.get_mem ..))

structure Packed (n : ℕ) (cap b : ℤ) extends Row n cap where
  score : ℤ
  checked : horner b data = score

structure ProductRow {p d} (n : ℕ) (a c b : ℤ) (right : Rows n (Packed p d b)) where
  lhs : Row n a
  answer : Packed p c b
  checked : dot lhs.data (right.data.map Packed.score) = answer.score

def leftMatrix {m n p a d c b} {right : Rows n (Packed p d b)}
    (pairs : Rows m (ProductRow n a c b right)) : Integers m n := fun i => (pairs.atFin i).lhs.atFin
def rightMatrix {n p d b} (right : Rows n (Packed p d b)) : Integers n p := fun i => (right.atFin i).atFin
def answerMatrix {m n p a d c b} {right : Rows n (Packed p d b)}
    (pairs : Rows m (ProductRow n a c b right)) : Integers m p := fun i => (pairs.atFin i).answer.atFin

theorem exact_rows {m n p a d c b} (right : Rows n (Packed p d b))
    (pairs : Rows m (ProductRow n a c b right))
    (hb : 0 < b ∧ 0 ≤ a ∧ 0 ≤ d ∧ (n:ℤ)*a*d+c < b) :
    leftMatrix pairs * rightMatrix right = answerMatrix pairs := by
  let scores k := (right.atFin k).score
  apply exact_mul _ _ _ scores b a d c hb
  · exact fun i => (pairs.atFin i).lhs.bound
  · exact fun i => (right.atFin i).bound
  · exact fun i => (pairs.atFin i).answer.bound
  · intro k
    rw [pack_list_eq, rightMatrix, Rows.collect]
    exact (right.atFin k).checked
  · intro i
    rw [dot_list,pack_list_eq,leftMatrix,answerMatrix, Rows.collect,Rows.collect]
    have eq : List.ofFn scores = right.data.map Packed.score := by
      rw [← right.collect, List.map_ofFn]; rfl
    rw [eq,(pairs.atFin i).answer.checked]
    exact (pairs.atFin i).checked

end Intval2Lean.RadixProduct
