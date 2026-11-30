import FiniteAvalanches.Electrical.Geometry.SignedPhysicalCharging
import FiniteAvalanches.Electrical.Physical.UnscaledPhysicalSquareSum
import FiniteAvalanches.Electrical.Energy
import FiniteAvalanches.Electrical.ChordSplit.CopiedDiagram

/-! The copy square as the physical square, and the boundary values and range of the signed trial. -/
namespace FiniteAvalanches.Electrical.PhysicalCharging
open StatementGeometry Plane _root_.FiniteAvalanches.Electrical.Geometry SplitStep ChordSplit
open scoped Classical BigOperators
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E]

/-- The two existing numerical converters are literally the same closed physical square. -/
lemma copySquare_eq_physicalSquare (J : CopiedGraph V E) (D : Source.PlaneEmbedding J)
    (alpha beta : V) (A : Source.OuterArc D alpha beta)
    (phi : V → ℝ) (psi : A.embedding.Face → ℝ) (e : E) :
    copySquare J D alpha beta A phi psi e =
      Physical.Unscaled.physicalSquare J D alpha beta A phi psi e := rfl

/-- The signed trial has alpha values zero/one, beta zero, and range [0,1]. -/
theorem signed_trial_boundary_and_range (J : CopiedGraph V E) (D : Source.PlaneEmbedding J)
    (alpha beta : V) (hne : alpha ≠ beta) (A : Source.OuterArc D alpha beta)
    (phi : V → ℝ) (psi : A.embedding.Face → ℝ) (sigma epsilon y0 : ℝ)
    (hsigma : sigma = 1 ∨ sigma = -1) (he : 0 < epsilon) :
    let f := signedSplitMidpointTrial J D alpha beta A phi psi sigma epsilon y0
    f (.inr false) = 0 ∧ f (.inr true) = 1 ∧
      f (.inl ⟨beta, hne.symm⟩) = 0 ∧ ∀ v, 0 ≤ f v ∧ f v ≤ 1 := by
  intro f
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [f, signedSplitMidpointTrial, ite_true]
  · exact signedSplitMidpointTrial_mem_unitInterval J D alpha beta A phi psi sigma epsilon y0 hsigma he

end
end FiniteAvalanches.Electrical.PhysicalCharging
