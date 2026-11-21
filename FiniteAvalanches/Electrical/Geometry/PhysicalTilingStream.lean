import FiniteAvalanches.Electrical.Geometry.BSSTStream

set_option autoImplicit false

open FiniteAvalanches.Electrical
open FiniteAvalanches.Electrical.StatementGeometry
open FiniteAvalanches.Electrical.BSST
open scoped Classical

/-! Physical chart sides on the source carriers `Source.PlaneEmbedding` and `Source.OuterArc`:
chart faces, the source edge square as a copied square, incident stream values and the squares
of zero-current copies. -/

namespace FiniteAvalanches.Electrical.PhysicalTiling

/-- The left face of an oriented edge chart is the chart's positive-side complement face. -/
theorem leftFace_eq_positiveChartFace {V E : Type} [Fintype V] [Fintype E]
    {J : CopiedGraph V E} (D : Source.PlaneEmbedding J) (e : E) :
    D.leftFace e = positiveChartFace D.drawing e (D.edgeChart e) := rfl

/-- The right face of an oriented edge chart is the chart's negative-side complement face. -/
theorem rightFace_eq_negativeChartFace {V E : Type} [Fintype V] [Fintype E]
    {J : CopiedGraph V E} (D : Source.PlaneEmbedding J) (e : E) :
    D.rightFace e = negativeChartFace D.drawing e (D.edgeChart e) := rfl

/-- Chart-compatible face labels agree with the actual physical sides of the edge chart. -/
theorem chart_sides_of_compatible {V E : Type} [Fintype V] [Fintype E]
    {J : CopiedGraph V E} (D : Source.PlaneEmbedding J) (face0 face1 : E → Face D.drawing)
    (hcharts : ∀ e (c : Source.EdgeChart D.drawing e),
      negativeChartFace D.drawing e c = face0 e ∧ positiveChartFace D.drawing e c = face1 e)
    (e : E) :
    D.rightFace e = face0 e ∧ D.leftFace e = face1 e :=
  ⟨(rightFace_eq_negativeChartFace D e).trans (hcharts e (D.edgeChart e)).1,
   (leftFace_eq_positiveChartFace D e).trans (hcharts e (D.edgeChart e)).2⟩

/-- With physical side labels, the source edge square is the literal BSST copied square. -/
theorem edgeSquare_eq_copiedSquare_of_faces {V E : Type} [Fintype V] [Fintype E]
    (J : CopiedGraph V E) (D : Source.PlaneEmbedding J) (alpha beta : V)
    (A : Source.OuterArc D alpha beta) (f0 f1 : E ⊕ Unit → Face A.embedding.drawing)
    (hf0 : ∀ z, A.embedding.rightFace z = f0 z) (hf1 : ∀ z, A.embedding.leftFace z = f1 z)
    (phi : V → ℝ) (psi : A.embedding.Face → ℝ) (e : E) :
    Source.edgeSquare D alpha beta A phi psi e =
      copiedSquare J phi psi (fun e => f0 (.inl e)) (fun e => f1 (.inl e)) e := by
  have h0 : A.embedding.rightFace (.inl e) = f0 (.inl e) := hf0 (.inl e)
  have h1 : A.embedding.leftFace (.inl e) = f1 (.inl e) := hf1 (.inl e)
  change Set.Icc (min (phi (J.left e)) (phi (J.right e))) (max (phi (J.left e)) (phi (J.right e))) ×ˢ
      Set.Icc (min (psi (A.embedding.leftFace (.inl e))) (psi (A.embedding.rightFace (.inl e))))
        (max (psi (A.embedding.leftFace (.inl e))) (psi (A.embedding.rightFace (.inl e)))) =
    Set.Icc (min (phi (J.left e)) (phi (J.right e))) (max (phi (J.left e)) (phi (J.right e))) ×ˢ
      Set.Icc (min (psi (f0 (.inl e))) (psi (f1 (.inl e))))
        (max (psi (f0 (.inl e))) (psi (f1 (.inl e))))
  rw [← h0, ← h1,
    min_comm (psi (A.embedding.leftFace (.inl e))) (psi (A.embedding.rightFace (.inl e))),
    max_comm (psi (A.embedding.leftFace (.inl e))) (psi (A.embedding.rightFace (.inl e)))]

/-- Membership in the set of stream values at faces incident to a vertex. -/
theorem mem_incidentValues {V E : Type} [Fintype V] [Fintype E] {J : CopiedGraph V E}
    (D : Drawing J) (psi : Face D → ℝ) (x : V) (y : ℝ) :
    y ∈ incidentValues D psi x ↔ ∃ F : Face D, BSST.incident D x F ∧ psi F = y := Iff.rfl

/-- A copy whose endpoints have equal voltage has equal stream values on its two sides,
so its square is the single point. -/
theorem physical_zero_current_square {V E : Type} [Fintype V] [Fintype E]
    (J : CopiedGraph V E) (D : Source.PlaneEmbedding J) (alpha beta : V)
    (A : Source.OuterArc D alpha beta) (phi : V → ℝ) (psi : A.embedding.Face → ℝ)
    (hpsi : Source.stream_spec D alpha beta A phi psi) (e : E)
    (hz : phi (J.left e) = phi (J.right e)) :
    Source.edgeSquare D alpha beta A phi psi e =
      {(phi (J.left e), psi (A.embedding.rightFace (.inl e)))} := by
  have hcur : psi (A.embedding.leftFace (.inl e)) - psi (A.embedding.rightFace (.inl e)) =
      phi (J.left e) - phi (J.right e) := hpsi.1 e
  have h0 : psi (A.embedding.leftFace (.inl e)) - psi (A.embedding.rightFace (.inl e)) = 0 := by
    rw [hcur, hz, sub_self]
  have hψ : psi (A.embedding.leftFace (.inl e)) = psi (A.embedding.rightFace (.inl e)) :=
    sub_eq_zero.mp h0
  simp only [Source.edgeSquare, hz, hψ, min_self, max_self, Set.Icc_self,
    Set.singleton_prod_singleton]

end FiniteAvalanches.Electrical.PhysicalTiling

#print axioms FiniteAvalanches.Electrical.PhysicalTiling.leftFace_eq_positiveChartFace
#print axioms FiniteAvalanches.Electrical.PhysicalTiling.rightFace_eq_negativeChartFace
#print axioms FiniteAvalanches.Electrical.PhysicalTiling.chart_sides_of_compatible
#print axioms FiniteAvalanches.Electrical.PhysicalTiling.edgeSquare_eq_copiedSquare_of_faces
#print axioms FiniteAvalanches.Electrical.PhysicalTiling.mem_incidentValues
#print axioms FiniteAvalanches.Electrical.PhysicalTiling.physical_zero_current_square
