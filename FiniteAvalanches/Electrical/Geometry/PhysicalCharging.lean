import FiniteAvalanches.Electrical.Geometry.PhysicalSharpRange
import FiniteAvalanches.Electrical.Geometry.Charging
import FiniteAvalanches.Electrical.Geometry.BoundaryMidpoints
import FiniteAvalanches.Electrical.Plane.SplitFormation

/-! Midpoint trial values and once-per-copy charging on physical squares.
The split-terminal height placement is an explicit geometric predecessor. -/
set_option autoImplicit false
namespace FiniteAvalanches.Electrical.PhysicalCharging
open StatementGeometry BSST Plane Geometry
open scoped Classical BigOperators
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E]

/-- The original copy's closed physical square, including zero-current points. -/
def copySquare (J : CopiedGraph V E) (D : Source.PlaneEmbedding J)
    (alpha beta : V) (A : Source.OuterArc D alpha beta)
    (phi : V → ℝ) (psi : A.embedding.Face → ℝ) (e : E) : Square :=
  ⟨min (phi (J.left e)) (phi (J.right e)),
    min (psi (A.embedding.leftFace (.inl e))) (psi (A.embedding.rightFace (.inl e))),
    |phi (J.left e)-phi (J.right e)|,abs_nonneg _⟩

/-- Midpoint of the full physical incident segment, using all incident faces. -/
def segmentMidpoint (J : CopiedGraph V E) (D : Source.PlaneEmbedding J)
    (alpha beta : V) (A : Source.OuterArc D alpha beta)
    (phi : V → ℝ) (psi : A.embedding.Face → ℝ) (x : V) : ℝ × ℝ :=
  (phi x,(sInf (incidentValues A.embedding.drawing psi x)+
    sSup (incidentValues A.embedding.drawing psi x))/2)

/-- Midpoint of the copied square's vertical side at a specified endpoint voltage. -/
def copySideMidpoint (J : CopiedGraph V E) (D : Source.PlaneEmbedding J)
    (alpha beta : V) (A : Source.OuterArc D alpha beta)
    (phi : V → ℝ) (psi : A.embedding.Face → ℝ) (x : V) (e : E) : ℝ × ℝ :=
  (phi x,(copySquare J D alpha beta A phi psi e).y+
    (copySquare J D alpha beta A phi psi e).side/2)

private lemma min_add_abs_sub_eq_max (u v : ℝ) : min u v + |u-v| = max u v := by
  rcases le_total u v with h | h
  · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

lemma copySquare_carrier (J : CopiedGraph V E) (D : Source.PlaneEmbedding J)
    (alpha beta : V) (A : Source.OuterArc D alpha beta)
    (phi : V → ℝ) (psi : A.embedding.Face → ℝ)
    (hpsi : Source.stream_spec D alpha beta A phi psi) (e : E) :
    (copySquare J D alpha beta A phi psi e).carrier =
      Source.edgeSquare D alpha beta A phi psi e := by
  change Set.Icc (min (phi (J.left e)) (phi (J.right e)))
      (min (phi (J.left e)) (phi (J.right e))+|phi (J.left e)-phi (J.right e)|) ×ˢ
    Set.Icc (min (psi (A.embedding.leftFace (.inl e))) (psi (A.embedding.rightFace (.inl e))))
      (min (psi (A.embedding.leftFace (.inl e))) (psi (A.embedding.rightFace (.inl e)))+
        |phi (J.left e)-phi (J.right e)|) = _
  rw [min_add_abs_sub_eq_max,← hpsi.1 e,min_add_abs_sub_eq_max]
  rfl

lemma copySideMidpoint_mem (J : CopiedGraph V E) (D : Source.PlaneEmbedding J)
    (alpha beta : V) (A : Source.OuterArc D alpha beta)
    (phi : V → ℝ) (psi : A.embedding.Face → ℝ) (x : V) (e : E)
    (he : J.left e=x ∨ J.right e=x) :
    copySideMidpoint J D alpha beta A phi psi x e ∈
      (copySquare J D alpha beta A phi psi e).carrier := by
  let Q := copySquare J D alpha beta A phi psi e
  have hx : min (phi (J.left e)) (phi (J.right e)) ≤ phi x ∧
      phi x ≤ max (phi (J.left e)) (phi (J.right e)) := by
    rcases he with he | he
    · rw [← he]; exact ⟨min_le_left _ _,le_max_left _ _⟩
    · rw [← he]; exact ⟨min_le_right _ _,le_max_right _ _⟩
  change phi x ∈ Set.Icc Q.x (Q.x+Q.side) ∧ Q.y+Q.side/2 ∈ Set.Icc Q.y (Q.y+Q.side)
  constructor
  · simpa only [Q,copySquare,min_add_abs_sub_eq_max,Set.mem_Icc] using hx
  · constructor <;> linarith [Q.side_nonneg]

lemma segmentMidpoint_mem (J : CopiedGraph V E) (D : Source.PlaneEmbedding J)
    (hc : (supportGraph J.left J.right).Preconnected)
    (alpha beta : V) (A : Source.OuterArc D alpha beta)
    (psi : A.embedding.Face → ℝ) (x : {v : V // v ≠ alpha ∧ v ≠ beta}) :
    segmentMidpoint J D alpha beta A (Source.voltage J alpha beta hc) psi x.val ∈
      BSST.vertexSegment (Source.voltage J alpha beta hc) x.val
        (sInf (incidentValues A.embedding.drawing psi x.val))
        (sSup (incidentValues A.embedding.drawing psi x.val)) := by
  obtain ⟨_,_,F,G,_,_,hlo,hhi,hmin,hmax,_⟩ :=
    PhysicalFaceStar14.physical_incident_values_extrema J D hc alpha beta A psi x
  have hle : psi F ≤ psi G := hlo.2 hhi.1
  simp only [segmentMidpoint,BSST.vertexSegment,Set.mem_prod,Set.mem_singleton_iff,Set.mem_Icc,
    hmin,hmax]
  exact ⟨True.intro,by constructor <;> linarith only [hle]⟩

/-- Source midpoint trial, beta grounded, with the two alpha copies at zero/one. -/
def splitMidpointTrial (J : CopiedGraph V E) (D : Source.PlaneEmbedding J)
    (alpha beta : V) (A : Source.OuterArc D alpha beta)
    (phi : V → ℝ) (psi : A.embedding.Face → ℝ) (epsilon y0 : ℝ) : SplitVertex alpha → ℝ
  | .inl x => if x.val=beta then 0 else angular epsilon y0 (segmentMidpoint J D alpha beta A phi psi x.val)
  | .inr k => if k then 1 else 0

end
end FiniteAvalanches.Electrical.PhysicalCharging
