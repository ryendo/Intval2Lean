import Intval2Lean.Scalar
import Intval2Lean.Diagonal

namespace Intval2Lean.Quad

abbrev MapCert {m n} (f : ℝ → ℝ) (a s : Boxes m n) :=
  ∀ i j x, (a i j).Holds x → (s i j).Holds (f x)

theorem map_join {u v w z} {f} {a e : Boxes u w} {b g : Boxes u z}
    {c h : Boxes v w} {d k : Boxes v z} (pa : MapCert f a e) (pb : MapCert f b g)
    (pc : MapCert f c h) (pd : MapCert f d k) : MapCert f (join a b c d) (join e g h k) := by
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j
  · simpa [join,Matrix.submatrix,Matrix.fromBlocks] using pa i j
  · simpa [join,Matrix.submatrix,Matrix.fromBlocks] using pb i j
  · simpa [join,Matrix.submatrix,Matrix.fromBlocks] using pc i j
  · simpa [join,Matrix.submatrix,Matrix.fromBlocks] using pd i j

end Intval2Lean.Quad
