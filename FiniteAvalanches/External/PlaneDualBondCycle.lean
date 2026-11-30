import FiniteAvalanches.Electrical.Geometry.SourceHDual
import FiniteAvalanches.Support.Plane.BondDualCycle

/-! A bond of a finite plane drawing gives a dual cycle of original copies. -/
open FiniteAvalanches.Electrical.StatementGeometry
open FiniteAvalanches.Electrical.Source
open FiniteAvalanches.Electrical.BSST
open scoped Classical
set_option autoImplicit false

namespace FiniteAvalanches.External

/-- A plane bond is a dual cycle, cut at one distinguished original copy. -/
theorem finite_plane_dual_bond_cycle : (
∀ {V E : Type} [Fintype V] [Fintype E]
    (J : CopiedGraph V E) (Q : Drawing J)
    (charts : ∀ e : E, EdgeChart Q e) (A : Finset V),
  (∀ x y : V, x ∈ A → y ∈ A →
    J.reaches (Finset.univ.filter fun e => J.left e ∈ A ∧ J.right e ∈ A) x y) →
  (∀ x y : V, x ∉ A → y ∉ A →
    J.reaches (Finset.univ.filter fun e => J.left e ∉ A ∧ J.right e ∉ A) x y) →
  ∀ marked : E,
    ((J.left marked ∈ A ∧ J.right marked ∉ A) ∨
      (J.right marked ∈ A ∧ J.left marked ∉ A)) →
  ∃ m : ℕ, ∃ vertices : Fin (m + 1) → Face Q,
    Function.Injective vertices ∧
    ∃ copies : Fin m ≃ {e : E // e ≠ marked ∧
      ((J.left e ∈ A ∧ J.right e ∉ A) ∨ (J.right e ∈ A ∧ J.left e ∉ A))},
      m + 1 = (Finset.univ.filter fun e : E =>
        (J.left e ∈ A ∧ J.right e ∉ A) ∨ (J.right e ∈ A ∧ J.left e ∉ A)).card ∧
      (∀ i : Fin m,
        (negativeChartFace Q (copies i).val (charts (copies i).val) = vertices i.castSucc ∧
          positiveChartFace Q (copies i).val (charts (copies i).val) = vertices i.succ) ∨
        (positiveChartFace Q (copies i).val (charts (copies i).val) = vertices i.castSucc ∧
          negativeChartFace Q (copies i).val (charts (copies i).val) = vertices i.succ)) ∧
      ((negativeChartFace Q marked (charts marked) = vertices 0 ∧
          positiveChartFace Q marked (charts marked) = vertices (Fin.last m)) ∨
        (positiveChartFace Q marked (charts marked) = vertices 0 ∧
          negativeChartFace Q marked (charts marked) = vertices (Fin.last m)))
  ) := by
  intro V E _ _ J Q charts A hA hAc marked hmarked
  obtain ⟨m, vertices, hinj, copies, hcard, hends, hfirst, hlast⟩ :=
    exists_indexed_dual_bond_cycle Q charts A hA hAc marked hmarked
  refine ⟨m, vertices, hinj, copies, ?_, hends, Or.inl ⟨hfirst, hlast⟩⟩
  convert hcard using 1
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl

end FiniteAvalanches.External
