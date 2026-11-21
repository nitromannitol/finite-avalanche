import FiniteAvalanches.Electrical.SplitStep.SignedBoundaryTrial
import FiniteAvalanches.Electrical.SplitStep.BoundaryPositive

/-! The physical trial on the literal original lattice copy and split carriers.
The original-face transport and boundary-step construction are separate conditional inputs. -/
namespace FiniteAvalanches.Electrical.SplitStep
open LatticeProb StatementGeometry Source BSST Plane.SourceLattice LatticeDrawing PhysicalCharging
open scoped Classical BigOperators
noncomputable section

/-- Unique source voltages agree on the entire original vertex carrier. -/
theorem original_physical_voltage_eq (D : Finset (Site 2)) (P : OneSet D)
    (hD : ((lattice 2).induce (↑D : Set (Site 2))).Connected) (marked : MarkedCopy D P) :
    Source.voltage (originalGraph D P marked) (alpha D P) (beta D P)
        (Repair8.graph_connected D P hD marked).preconnected = Repair8.voltage D P hD marked :=
  Repair8.voltage_unique D P hD marked _
    (Source.voltage_spec _ _ _ (by intro h; cases h) _)

/-- Every alpha copy has exactly its positive original opposite-endpoint current as its side. -/
theorem original_alpha_abs_current_eq (D : Finset (Site 2)) (P : OneSet D)
    (hD : ((lattice 2).induce (↑D : Set (Site 2))).Connected) (marked : MarkedCopy D P)
    (e : {e : Copy D P marked // copyA D P marked e = alpha D P ∨ copyB D P marked e = alpha D P}) :
    |Repair8.voltage D P hD marked (copyA D P marked e.val) -
        Repair8.voltage D P hD marked (copyB D P marked e.val)| =
      Repair8.voltage D P hD marked (if copyA D P marked e.val = alpha D P
        then copyB D P marked e.val else copyA D P marked e.val) := by
  have hp := boundary_voltage_pos_le_one D P hD marked e
  have ha := (Repair8.voltage_spec D P hD marked).1
  by_cases hl : copyA D P marked e.val = alpha D P
  · rw [if_pos hl] at hp ⊢
    rw [hl, ha, zero_sub, abs_neg, abs_of_pos hp.1]
  · have hr := e.property.resolve_left hl
    rw [if_neg hl] at hp ⊢
    rw [hr, ha, sub_zero, abs_of_pos hp.1]

end
end FiniteAvalanches.Electrical.SplitStep
