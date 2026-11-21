import FiniteAvalanches.Electrical.Physical.UnscaledSquareSum
import FiniteAvalanches.Electrical.Geometry.PhysicalTilingStream
import FiniteAvalanches.Electrical.Plane.SquareSlices

/-! The sharp sum on the existing physical BSST carrier, without constructing a new drawing. -/

open Set
open scoped BigOperators Classical
open FiniteAvalanches.Electrical.Geometry
open FiniteAvalanches.Electrical.StatementGeometry

namespace FiniteAvalanches.Electrical.Physical.Unscaled

/-- The literal original copied voltage/stream coordinates as an ordinary square.
Its carrier equals the source edge square when the actual stream equation holds. -/
noncomputable def physicalSquare {V E : Type} [Fintype V] [Fintype E]
    (J : CopiedGraph V E) (D : Source.PlaneEmbedding J) (alpha beta : V)
    (A : Source.OuterArc D alpha beta) (phi : V → ℝ) (psi : A.embedding.Face → ℝ)
    (e : E) : Square where
  x := min (phi (J.left e)) (phi (J.right e))
  y := min (psi (A.embedding.leftFace (.inl e))) (psi (A.embedding.rightFace (.inl e)))
  side := |phi (J.left e) - phi (J.right e)|
  side_nonneg := abs_nonneg _

private theorem min_add_abs_sub (u v : ℝ) : min u v + |u - v| = max u v := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Full closed carriers match the actual source squares, including the side-zero point. -/
theorem physicalSquare_carrier {V E : Type} [Fintype V] [Fintype E]
    (J : CopiedGraph V E) (D : Source.PlaneEmbedding J) (alpha beta : V)
    (A : Source.OuterArc D alpha beta) (phi : V → ℝ) (psi : A.embedding.Face → ℝ)
    (hpsi : Source.stream_spec D alpha beta A phi psi) (e : E) :
    (physicalSquare J D alpha beta A phi psi e).carrier =
      Source.edgeSquare D alpha beta A phi psi e := by
  dsimp only [physicalSquare, Square.carrier, Source.edgeSquare]
  rw [min_add_abs_sub, ← hpsi.1 e, min_add_abs_sub]

end FiniteAvalanches.Electrical.Physical.Unscaled
