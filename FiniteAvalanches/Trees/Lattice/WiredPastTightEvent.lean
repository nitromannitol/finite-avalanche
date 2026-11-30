import FiniteAvalanches.Trees.Lattice.PastCylinderLimit
import FiniteAvalanches.Trees.Lattice.WiredCutComponents
import FiniteAvalanches.Trees.Lattice.WiredIncidentPattern
import FiniteAvalanches.Trees.Lattice.WiredTreePasts
import FiniteAvalanches.Wilson.Lattice.FiniteExitRay

/-! The local dual certificate traps the past in the actual wired box. -/

set_option autoImplicit false

namespace FiniteAvalanches.Trees.Lattice

open LatticeProb MeasureTheory FiniteAvalanches.Sandpile FiniteAvalanches.Trees
open CurrentPastCylinder
open scoped Classical

private noncomputable def wiredSiteVertex (N : ℕ) (z : Site 2) : FiniteWired.Vertex N :=
  if h : FiniteWired.inBox N z then some (FiniteWired.activeOfSite N z h) else none

private theorem wiredSiteVertex_site {N : ℕ} (a : FiniteWired.Active N) :
    wiredSiteVertex N (FiniteWired.site a) = some a := by
  unfold wiredSiteVertex
  let ha : FiniteWired.inBox N (FiniteWired.site a) := fun i => (a i).property
  exact (dite_eq_left ha).trans (congrArg some (FiniteWired.site_injective N rfl))

private theorem wiredSiteVertex_active {N : ℕ} {z : Site 2}
    (hz : FiniteWired.inBox N z) :
    wiredSiteVertex N z = some (FiniteWired.activeOfSite N z hz) := dite_eq_left hz

private theorem wiredTreeLink_box (N : ℕ) (t : (WiredTrees.graph N).SpanningTree) :
    WiredTreeLink (T := (WiredTrees.graph N).toSimple t.val) none
      (wiredSiteVertex N) (boxSites N) (wiredField t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy he
    rw [wiredSiteVertex_active ((mem_box_sites N x).mp hx),
      wiredSiteVertex_active ((mem_box_sites N y).mp hy)] at he
    exact congrArg FiniteWired.site (Option.some.inj he)
  · intro x hx
    rw [wiredSiteVertex_active ((mem_box_sites N x).mp hx)]
    exact Option.some_ne_none _
  · rintro (_ | a)
    · exact Or.inl rfl
    · exact Or.inr ⟨FiniteWired.site a, (mem_box_sites N _).mpr (fun i => (a i).property),
        (wiredSiteVertex_site a).symm⟩
  · intro x hx y hy
    rw [wiredSiteVertex_active ((mem_box_sites N x).mp hx),
      wiredSiteVertex_active ((mem_box_sites N y).mp hy)]
    exact wiredTree_adj_iff_wiredField t _ _
  · intro x y hadj
    obtain ⟨i, _, he⟩ := (wiredField_eq_true t ⟨s(x, y), hadj.1⟩).mp hadj.2
    have ha : FiniteWired.site i.val.1 ∈ boxSites N :=
      (mem_box_sites N _).mpr fun j => (i.val.1 j).property
    have hb : FiniteWired.site i.val.2 ∈ boxSites N :=
      (mem_box_sites N _).mpr fun j => (i.val.2 j).property
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨h₁ ▸ ha, h₂ ▸ hb⟩
    · exact ⟨h₂ ▸ hb, h₁ ▸ ha⟩
  · intro x hx hadj
    rw [wiredSiteVertex_active ((mem_box_sites N x).mp hx)] at hadj
    obtain ⟨e, _, he⟩ := Wilson.Lattice.FiniteExitRay.copied_exit hadj
    refine ⟨x + FiniteWired.step e.val.2, CurrentIncidentPattern.lattice_adj_step x e.val.2, ?_⟩
    have h := e.property
    rw [he] at h
    exact fun hz => h ((mem_box_sites N _).mp hz)

private theorem mem_finitePastEvent_of_not_tight {N : ℕ} {x : Site 2}
    (hx : FiniteWired.inBox N x) (k : ℕ)
    (hnb : ∀ z, (lattice 2).Adj x z → z ∈ boxSites N)
    (hbox : ∀ z : Site 2, |z 0| ≤ k → |z 1| ≤ k →
      ∀ v, (lattice 2).Adj z v → v ∈ boxSites N)
    (t : (WiredTrees.graph N).SpanningTree) (htight : wiredField t ∉ tightEvent x (centeredBox k)) :
    t ∈ finitePastEvent x (boxSites k) N := by
  let a := FiniteWired.activeOfSite N x hx
  refine ⟨a, rfl, ?_⟩
  rw [Multigraph.past_eq_descendants]
  intro b hb
  cases b with
  | none =>
    have hpath : RootedPaths.path ((WiredTrees.graph N).toSimple_isTree t.property)
        (none : FiniteWired.Vertex N) none = SimpleGraph.Walk.nil :=
      RootedPaths.path_eq _ _ SimpleGraph.Walk.IsPath.nil
    change some a ∈ (RootedPaths.path ((WiredTrees.graph N).toSimple_isTree t.property)
      (none : FiniteWired.Vertex N) none).support at hb
    rw [hpath] at hb
    simp at hb
  | some b =>
    change some a ∈ (RootedPaths.path ((WiredTrees.graph N).toSimple_isTree t.property)
      none (some b)).support at hb
    have hbpast : wiredSiteVertex N x ∈
        (RootedPaths.path ((WiredTrees.graph N).toSimple_isTree t.property)
          none (wiredSiteVertex N (FiniteWired.site b))).support := by
      rw [wiredSiteVertex_active hx, wiredSiteVertex_site b]
      exact hb
    have hbN : FiniteWired.site b ∈ boxSites N :=
      (mem_box_sites N _).mpr fun i => (b i).property
    obtain ⟨h0, h1⟩ := inPast_bounded
      (hT := (WiredTrees.graph N).toSimple_isTree t.property) (wiredTreeLink_box N t)
      ((mem_box_sites N x).mpr hx) hnb hbox htight hbN hbpast
    rw [some_mem_activeLift]
    apply (mem_box_sites k _).mpr
    intro i
    fin_cases i
    · exact abs_le.mp h0
    · exact abs_le.mp h1

/-- An actual vertex past in the finite wired box can escape only if the local
dual certificate fails. -/
theorem finitePastEvent_compl_le_tightEvent {N : ℕ} {x : Site 2}
    (hx : FiniteWired.inBox N x) (k : ℕ)
    (hnb : ∀ z, (lattice 2).Adj x z → z ∈ boxSites N)
    (hbox : ∀ z : Site 2, |z 0| ≤ k → |z 1| ≤ k →
      ∀ v, (lattice 2).Adj z v → v ∈ boxSites N) :
    (WiredTrees.law N) (finitePastEvent x (boxSites k) N)ᶜ ≤
      finiteLaw N (tightEvent x (centeredBox k)) := by
  rw [finiteLaw_apply _ _ (isClopen_tightEvent _ _).isClosed.measurableSet]
  apply measure_mono
  intro t ht
  change wiredField t ∈ tightEvent x (centeredBox k)
  by_contra hg
  exact ht (mem_finitePastEvent_of_not_tight hx k hnb hbox t hg)

end FiniteAvalanches.Trees.Lattice
