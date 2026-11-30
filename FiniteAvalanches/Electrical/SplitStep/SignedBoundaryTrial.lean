import FiniteAvalanches.Electrical.Geometry.SignedPhysicalEnergy
import FiniteAvalanches.Electrical.SplitStep.OrderedBoundary

/-! The alpha-side midpoint of a physical copy square. -/
namespace FiniteAvalanches.Electrical.PhysicalCharging
open StatementGeometry Plane _root_.FiniteAvalanches.Electrical.Geometry SplitStep ChordSplit
open scoped Classical BigOperators
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E]

private lemma min_add_half_abs_sub (a b : ℝ) : min a b + |a - b| / 2 = (a + b) / 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- The physical alpha-side midpoint is the average of the two actual incident stream heights. -/
lemma copySquare_midpoint_eq (J : CopiedGraph V E) (D : Source.PlaneEmbedding J)
    (alpha beta : V) (A : Source.OuterArc D alpha beta)
    (phi : V → ℝ) (psi : A.embedding.Face → ℝ)
    (hpsi : Source.stream_spec D alpha beta A phi psi) (e : E) :
    (copySquare J D alpha beta A phi psi e).y +
        (copySquare J D alpha beta A phi psi e).side / 2 =
      (psi (A.embedding.leftFace (.inl e)) + psi (A.embedding.rightFace (.inl e))) / 2 := by
  change min _ _ + |phi (J.left e) - phi (J.right e)| / 2 = _
  rw [← hpsi.1 e, min_add_half_abs_sub]

end
end FiniteAvalanches.Electrical.PhysicalCharging
