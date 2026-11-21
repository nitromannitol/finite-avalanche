import FiniteAvalanches.Electrical.Geometry.SourceMarkedFace
import FiniteAvalanches.Electrical.Reference.Connected

/-! Conditional placement of the actual source drawing and its marked common face. -/
set_option autoImplicit false
namespace FiniteAvalanches.Electrical.LatticeDrawing
open LatticeProb hiding Plane
open FiniteAvalanches.Electrical.StatementGeometry
open FiniteAvalanches.Electrical.Source (Plane drawingTrace EdgeChart OuterArc)
open FiniteAvalanches.Electrical.BSST (Face faceRegion incident)
open FiniteAvalanches.Electrical.DrawingContraction (restrictDrawing)
open FiniteAvalanches.Electrical.Plane.SourceLattice
open FiniteAvalanches.Electrical.LatticeCell
open scoped Classical
noncomputable section

end
end FiniteAvalanches.Electrical.LatticeDrawing
