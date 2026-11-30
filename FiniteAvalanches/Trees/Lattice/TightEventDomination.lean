import FiniteAvalanches.Trees.Lattice.TightEvents
import FiniteAvalanches.Wilson.Lattice.SiteRootBox
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Domination of local dual-certification failures by the infinite wired tree law. -/

set_option autoImplicit false

namespace FiniteAvalanches.Trees.Lattice

open LatticeProb MeasureTheory Filter Topology FiniteAvalanches.Sandpile FiniteAvalanches.Trees
open FiniteAvalanches.Wilson.Lattice.SiteRoots FiniteAvalanches.Wilson.Lattice.WiredBoxCopies
open scoped Classical ENNReal

noncomputable section

/-- Increasing primal bits on the determining stencil preserve a certification failure. -/
theorem tightEvent_mono_stencil (b : Site 2) (W : Finset (Site 2)) {ω ω' : EdgeField}
    (h : ∀ e ∈ edgesAt {b} ∪ (edgesAt W).image primalOf, ω e = true → ω' e = true) :
    ω ∈ tightEvent b W → ω' ∈ tightEvent b W := by
  rintro ⟨e, hbe, he, hno⟩
  refine ⟨e, hbe, h e (Finset.mem_union_left _ (mem_edgesAt_singleton e hbe)) he, ?_⟩
  rintro ⟨u, v, huv, hp⟩
  refine hno ⟨u, v, huv, Relation.ReflTransGen.mono (fun y z hyz => ?_) u v hp⟩
  refine ⟨hyz.1, hyz.2.1, hyz.2.2.1, ?_⟩
  have hm := h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (mem_edgesAt hyz.2.2.1 (Or.inl hyz.1))))
  have hd := hyz.2.2.2
  rw [dualField_apply] at hd ⊢
  cases ho : ω (primalOf ⟨s(y, z), hyz.2.2.1⟩) <;>
    cases ho' : ω' (primalOf ⟨s(y, z), hyz.2.2.1⟩) <;> simp_all

/-- Increasing events determined by a finite stencil are dominated as the root set shrinks. -/
theorem forestLaw_mono_stencil {Γ Γ' : Set (Site 2)} (hΓΓ' : Γ ⊆ Γ') (N : ℕ)
    (E : Finset LatticeEdge) (A : Set EdgeField) (hA : MeasurableSet A)
    (hinc : ∀ ω ω' : EdgeField, (∀ e ∈ E, ω e = true → ω' e = true) → ω ∈ A → ω' ∈ A)
    (hE : ∀ e ∈ E, ∀ z ∈ e.val, z ∈ Γ) :
    forestLaw Γ N A ≤ forestLaw Γ' N A := by
  let G := WiredTrees.graph N
  let ev : Set (Finset (FiniteWired.Edge N)) := {F | forestField Γ F ∈ A}
  have hfield : ∀ F : Finset (FiniteWired.Edge N), ∀ e ∈ E,
      forestField Γ F e = forestField Γ' F e := by
    intro F e he
    apply Bool.eq_iff_iff.mpr
    rw [forestField_eq_true, forestField_eq_true]
    exact ⟨fun ⟨c, hc, hce, hz⟩ => ⟨c, hc, hce, fun z hz' => hΓΓ' (hz z hz')⟩,
      fun ⟨c, hc, hce, _⟩ => ⟨c, hc, hce, hE e he⟩⟩
  have hev : {F : Finset (FiniteWired.Edge N) | forestField Γ' F ∈ A} = ev := by
    ext F
    constructor <;> intro hF
    · exact hinc _ _ (fun e he h => (hfield F e he).symm ▸ h) hF
    · exact hinc _ _ (fun e he h => (hfield F e he) ▸ h) hF
  have hins : ∀ F ∈ ev, ∀ c, insert c F ∈ ev := by
    intro F hF c
    apply hinc _ _ _ hF
    intro e he h
    rw [forestField_eq_true] at h ⊢
    obtain ⟨d, hd, hde, hz⟩ := h
    exact ⟨d, Finset.mem_insert_of_mem hd, hde, hz⟩
  have hroots : (roots Γ' N).val ⊆ (roots Γ N).val := by
    intro v hv
    cases v with
    | none => trivial
    | some x => exact fun h => hv (hΓΓ' h)
  have hconn := graph_reaches N
  have hc := G.supportGraph_preconnected_of_reaches hconn
  have hR : (roots Γ N).val.Nonempty := ⟨none, trivial⟩
  have hR' : (roots Γ' N).val.Nonempty := ⟨none, trivial⟩
  have hle := G.range_rootProjection_antitone (Set.toFinset_subset_toFinset.mpr hroots)
    (Set.toFinset_nonempty.mpr hR') (Set.toFinset_nonempty.mpr hR) hc
  have hd := FiniteAvalanches.External.lyons_nestedProjectionDomination
    (G.rootProjection (roots Γ N).val.toFinset (Set.toFinset_nonempty.mpr hR) hc)
    (G.rootProjection (roots Γ' N).val.toFinset (Set.toFinset_nonempty.mpr hR') hc)
    (G.rootProjection_transpose _ (Set.toFinset_nonempty.mpr hR) hc)
    (G.rootProjection_idempotent _ (Set.toFinset_nonempty.mpr hR) hc)
    (G.rootProjection_transpose _ (Set.toFinset_nonempty.mpr hR') hc)
    (G.rootProjection_idempotent _ (Set.toFinset_nonempty.mpr hR') hc)
    hle
    (G.uniformRootedForestMass (roots Γ N).val hR hconn)
    (G.uniformRootedForestMass (roots Γ' N).val hR' hconn)
    (G.uniformRootedForestMass_nonneg _ hR hconn)
    (G.uniformRootedForestMass_nonneg _ hR' hconn)
    (G.uniformRootedForestMass_set_inclusion_det _ hR hconn)
    (G.uniformRootedForestMass_set_inclusion_det _ hR' hconn)
  have hl := forestLaw_toReal_eq_sum Γ N A hA
  have hr := forestLaw_toReal_eq_sum Γ' N A hA
  rw [hev] at hr
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _), hl, hr]
  exact hd.1 ev hins

/-- A local certification failure is more likely in the infinite wired tree than in a
box containing the endpoints of its determining edges. -/
theorem finiteLaw_tightEvent_le (N : ℕ) (b : Site 2) (W : Finset (Site 2))
    (hN : ∀ e ∈ edgesAt {b} ∪ (edgesAt W).image primalOf,
      ∀ z ∈ e.val, FiniteWired.inBox N z) :
    finiteLaw N (tightEvent b W) ≤ (squareLatticeUST : Measure EdgeField) (tightEvent b W) := by
  have ht : Tendsto (fun L => finiteLaw L (tightEvent b W)) atTop
      (𝓝 ((squareLatticeUST : Measure EdgeField) (tightEvent b W))) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' squareLatticeUST_tendsto
      (by rw [(isClopen_tightEvent b W).frontier_eq]; exact measure_empty)
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop N] with L hNL
  rw [← forestLaw_boxSet N, forestLaw_eq_of_le (boxSet N) hNL (fun _ hx => hx),
    ← forestLaw_boxSet L]
  exact forestLaw_mono_stencil (fun _ hx => inBox_mono hNL hx) L _ _
    (isClopen_tightEvent b W).isClosed.measurableSet
    (fun _ _ h => tightEvent_mono_stencil b W h) hN

end

end FiniteAvalanches.Trees.Lattice
