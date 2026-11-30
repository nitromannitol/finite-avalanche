import FiniteAvalanches.Trees.Lattice.PastFourPathEvents
import FiniteAvalanches.Trees.Lattice.EuclideanPathTail
import FiniteAvalanches.Trees.Lattice.TightEvents

/-! The four adjacent dual paths control failure of local dual certification. -/

set_option autoImplicit false

namespace FiniteAvalanches.Trees.Lattice.PastTail

open LatticeProb MeasureTheory
open scoped Classical BigOperators

private theorem dualLinked_of_walk_in {ω : EdgeField} {W : Set (Site 2)} {u v : Site 2}
    (p : (toGraph (dualField ω)).Walk u v) (hp : ∀ z ∈ p.support, z ∈ W) :
    DualLinked ω W u v := by
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons h p ih =>
    exact Relation.ReflTransGen.head
      ⟨hp _ List.mem_cons_self, hp _ (List.mem_cons_of_mem _ p.start_mem_support), h⟩
      (ih fun z hz => hp z (List.mem_cons_of_mem _ hz))

private theorem exists_incidentBase_of_mem {v : Site 2} {e : LatticeEdge} (hv : v ∈ e.val) :
    ∃ j : Fin 2 × Bool, incidentBase v j = edgeEquiv.symm e := by
  let p := edgeEquiv.symm e
  have he : baseEdge p = e := edgeEquiv.apply_symm_apply e
  rw [← he] at hv
  change v ∈ s(p.1, p.1 + unit p.2) at hv
  rcases Sym2.mem_iff.mp hv with hv | hv
  · exact ⟨(p.2, false), Prod.ext hv rfl⟩
  · refine ⟨(p.2, true), Prod.ext ?_ rfl⟩
    change v - unit p.2 = p.1
    rw [hv, add_sub_cancel_right]

private theorem tightEvent_mem_four_paths {ω : EdgeField} (hT : IsTree (dualField ω))
    (v : Site 2) (W : Finset (Site 2)) (k : ℝ)
    (hW : ∀ j : Fin 2 × Bool, BarlowMasson.euclideanBall
      ((dualBaseInv (incidentBase v j)).1 + unit (dualBaseInv (incidentBase v j)).2) k ⊆
      (W : Set (Site 2))) (h : ω ∈ tightEvent v W) :
    ω ∈ ⋃ j : Fin 2 × Bool, adjacentDualEscape v j k := by
  obtain ⟨e, hv, _, hn⟩ := h
  obtain ⟨j, hj⟩ := exists_incidentBase_of_mem hv
  apply Set.mem_iUnion.mpr
  refine ⟨j, ?_⟩
  let d := dualBaseInv (incidentBase v j)
  change dualField ω ∈ BarlowMasson.treePathLeavesEuclidean (d.1 + unit d.2) d.1 k
  by_contra hnpath
  let p := BarlowMasson.treePath (dualField ω) hT (d.1 + unit d.2) d.1
  apply hn
  refine ⟨d.1 + unit d.2, d.1, ?_, dualLinked_of_walk_in p ?_⟩
  · change (baseEdge (dualBaseInv (edgeEquiv.symm e))).val = s(d.1 + unit d.2, d.1)
    rw [← hj]
    exact Sym2.eq_swap
  · intro z hz
    apply hW j
    by_contra hfar
    exact hnpath ⟨hT, z, hz, hfar⟩

/-- Failure of a local dual certificate has the adjacent-path tail whenever the
window contains the four balls centered at the incident dual endpoints. -/
theorem tightEvent_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Site 2) (W : Finset (Site 2)) (k : ℝ), 1 ≤ k →
      (∀ j : Fin 2 × Bool, BarlowMasson.euclideanBall
        ((dualBaseInv (incidentBase v j)).1 + unit (dualBaseInv (incidentBase v j)).2) k ⊆
        (W : Set (Site 2))) →
      (squareLatticeUST : Measure EdgeField).real (tightEvent v W) ≤ C * k ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨C, hC, hpath⟩ := BarlowMasson.dual_adjacent_path_euclidean_tail
  refine ⟨4 * C, by positivity, ?_⟩
  intro v W k hk hW
  have hae : tightEvent v W ≤ᵐ[(squareLatticeUST : Measure EdgeField)]
      ⋃ j : Fin 2 × Bool, adjacentDualEscape v j k := by
    filter_upwards [squareLatticeUST_ae_four_path_reduction] with ω hω h
    obtain ⟨_, _, hT, _⟩ := hω
    exact tightEvent_mem_four_paths hT v W k hW h
  calc
    (squareLatticeUST : Measure EdgeField).real (tightEvent v W) ≤
        (squareLatticeUST : Measure EdgeField).real
          (⋃ j : Fin 2 × Bool, adjacentDualEscape v j k) :=
      ENNReal.toReal_mono (by finiteness) (measure_mono_ae hae)
    _ ≤ ∑ j : Fin 2 × Bool, (squareLatticeUST : Measure EdgeField).real (adjacentDualEscape v j k) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin 2 × Bool, C * k ^ (-(1 / 3 : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      let d := dualBaseInv (incidentBase v j)
      exact hpath (d.1 + unit d.2) d.1
        (show (lattice 2).Adj d.1 (d.1 + unit d.2) from ⟨d.2, Or.inl rfl⟩).symm k hk
    _ = (4 * C) * k ^ (-(1 / 3 : ℝ)) := by simp; ring

end FiniteAvalanches.Trees.Lattice.PastTail
