import FiniteAvalanches.Electrical.Geometry.PolarDual
import FiniteAvalanches.External.BSST

/-! The registered intrinsic construction gives the literal source stream for
EVERY given physical outer arc, with original copied currents and ground. -/
set_option autoImplicit false
namespace FiniteAvalanches.Electrical.Source
open StatementGeometry BSST
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E]

/-- In the predetermined physical polar-dual orientation, stream INCREMENTS are
primal currents; dual unit-current gradients therefore have the opposite sign. -/
theorem polar_stream_copy (J : CopiedGraph V E) (D : PlaneEmbedding J)
    (alpha beta : V) (A : OuterArc D alpha beta) (phi : V → ℝ)
    (psi : A.embedding.Face → ℝ) (hpsi : stream_spec D alpha beta A phi psi) (e : E) :
    psi ((polarDual A).right e) - psi ((polarDual A).left e) = phi (J.left e)-phi (J.right e) ∧
      psi (polarGround A) = 0 ∧ psi (polarSource A) = mass J phi :=
  ⟨hpsi.1 e,hpsi.2.2.1,hpsi.2.2.2⟩

end
end FiniteAvalanches.Electrical.Source
