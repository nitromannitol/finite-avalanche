import CurrentSource.MinimumCornerTransfer
import FiniteAvalanches.Electrical.Physical.Undilated.Meaning

/-! The undilated physical square sum consumes the minimum-face corner transfer. -/

namespace FiniteAvalanches.Electrical.Plane.SourceLattice.CurrentMinimumCorners
open LatticeProb
open FiniteAvalanches.Electrical.StatementGeometry
open FiniteAvalanches.Electrical.Source
open FiniteAvalanches.Electrical.BSST
open FiniteAvalanches.Electrical.Geometry
open FiniteAvalanches.Electrical.Physical.Unscaled
open FiniteAvalanches.Electrical.Physical.Undilated
open CurrentRegularPhysical
open scoped Classical BigOperators
noncomputable section

variable (D : Finset (Site 2)) (P : OneSet D) (marked : MarkedCopy D P)

/-- Uniqueness identifies the physical two-terminal solve with the original source voltage. -/
theorem source_voltage_eq_physical
    (hD : ((lattice 2).induce (↑D : Set (Site 2))).Connected) :
    Source.voltage (sourceGraph D P marked) (alpha D P) (beta D P)
      (Repair8.graph_connected D P hD marked).preconnected = Repair8.voltage D P hD marked :=
  Repair8.voltage_unique D P hD marked _
    (Source.voltage_spec _ _ _ (by simp [alpha, beta]) _)

/-- The corner oscillation is the literal undilated physical-square oscillation. -/
theorem edgeOsc_eq_physicalSquare (Q : PlaneEmbedding (sourceGraph D P marked))
    (A : OuterArc Q (alpha D P) (beta D P)) (phi : Vertex D P → ℝ)
    (psi : A.embedding.Face → ℝ) (hpsi : stream_spec Q (alpha D P) (beta D P) A phi psi)
    (epsilon y0 : ℝ) (hepsilon : 0 < epsilon) (e : Copy D P marked) :
    edgeOsc D P marked Q A phi psi epsilon y0 hepsilon e =
      (physicalSquare (sourceGraph D P marked) Q (alpha D P) (beta D P) A phi psi e).angularOsc
        epsilon y0 1 (by norm_num) hepsilon := by
  unfold edgeOsc Square.angularOsc Geometry.oscillation
  rw [square_dilate_one, physicalSquare_carrier _ _ _ _ _ _ _ hpsi]

end
end FiniteAvalanches.Electrical.Plane.SourceLattice.CurrentMinimumCorners
