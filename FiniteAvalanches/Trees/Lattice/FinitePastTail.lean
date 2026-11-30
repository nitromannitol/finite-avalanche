import FiniteAvalanches.Trees.Lattice.TightEventDomination
import FiniteAvalanches.Trees.Lattice.TightEventTail
import FiniteAvalanches.Trees.Lattice.WiredPastTightEvent
import FiniteAvalanches.Wilson.Lattice.WiredDualFaceIncident

/-! A uniform past-radius estimate in finite wired boxes. -/

set_option autoImplicit false

namespace FiniteAvalanches.Trees.Lattice.PastTail

open LatticeProb MeasureTheory FiniteAvalanches.Sandpile
open CurrentPastCylinder FiniteAvalanches.Wilson.Lattice
open scoped Classical

private theorem unit_bounds (i j : Fin 2) : 0 ≤ unit j i ∧ unit j i ≤ 1 := by
  by_cases h : i = j <;> simp [unit, h]

private theorem unit_dual_sum (i j : Fin 2) : unit j i + unit (1 - j) i = 1 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem near_base_of_mem_edgesAt {W : Finset (Site 2)} {e : LatticeEdge}
    (he : e ∈ edgesAt W) :
    ∃ a ∈ W, ∃ p : Site 2 × Fin 2, e = baseEdge p ∧ ∀ i : Fin 2, p.1 i ≤ a i ∧ a i ≤ p.1 i + 1 := by
  obtain ⟨⟨x, j⟩, hx, rfl⟩ := Finset.mem_image.mp he
  have hx' := (Finset.mem_product.mp hx).1
  have near (i₀ : Fin 2) (h : x ∈ W.image (· - unit i₀)) :
      ∃ a ∈ W, ∀ i : Fin 2, x i ≤ a i ∧ a i ≤ x i + 1 := by
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h
    refine ⟨a, ha, ?_⟩
    intro i
    rw [← heq, Pi.sub_apply]
    obtain ⟨h0, h1⟩ := unit_bounds i i₀
    omega
  rcases Finset.mem_union.mp hx' with hx' | hx'
  · rcases Finset.mem_union.mp hx' with hxW | hxW
    · refine ⟨x, hxW, (x, j), rfl, fun i => ?_⟩
      change x i ≤ x i ∧ x i ≤ x i + 1
      omega
    · obtain ⟨a, ha, hnear⟩ := near 0 hxW
      exact ⟨a, ha, (x, j), rfl, hnear⟩
  · obtain ⟨a, ha, hnear⟩ := near 1 hx'
    exact ⟨a, ha, (x, j), rfl, hnear⟩

private theorem edge_and_primal_vertices_inBox_succ {W : Finset (Site 2)} {M : ℕ}
    (hW : ∀ x ∈ W, FiniteWired.inBox M x) {e : LatticeEdge} (he : e ∈ edgesAt W) :
    (∀ z ∈ e.val, FiniteWired.inBox (M + 1) z) ∧
      (∀ z ∈ (primalOf e).val, FiniteWired.inBox (M + 1) z) := by
  obtain ⟨a, ha, ⟨x, j⟩, rfl, hnear⟩ := near_base_of_mem_edgesAt he
  change ∀ i : Fin 2, x i ≤ a i ∧ a i ≤ x i + 1 at hnear
  have hshift (u : Site 2) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
      FiniteWired.inBox (M + 1) (x + u) := by
    intro i
    rw [Nat.cast_add, Nat.cast_one, Pi.add_apply]
    obtain ⟨ha₀, ha₁⟩ := hW a ha i
    obtain ⟨hx₀, hx₁⟩ := hnear i
    obtain ⟨hu₀, hu₁⟩ := hu i
    omega
  have hx : FiniteWired.inBox (M + 1) x := by
    simpa only [add_zero] using hshift 0 (fun _ => ⟨le_rfl, zero_le_one⟩)
  have hy := hshift (unit j) (fun i => unit_bounds i j)
  have hz : FiniteWired.inBox (M + 1) (x + unit j + unit (1 - j)) := by
    rw [add_assoc]
    apply hshift
    intro i
    rw [Pi.add_apply, unit_dual_sum]
    exact ⟨zero_le_one, le_rfl⟩
  constructor
  · intro z hz'
    change z ∈ s(x, x + unit j) at hz'
    rcases Sym2.mem_iff.mp hz' with rfl | rfl
    · exact hx
    · exact hy
  · intro z hz'
    have hEq : primalOf (baseEdge (x, j)) = baseEdge (x + unit j, 1 - j) := by
      change edgeEquiv (dualBase (edgeEquiv.symm (edgeEquiv (x, j)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [hEq] at hz'
    change z ∈ s(x + unit j, x + unit j + unit (1 - j)) at hz'
    rcases Sym2.mem_iff.mp hz' with rfl | rfl
    · exact hy
    · exact hz

private theorem inBox_of_mem_centeredBox {M : ℕ} {x : Site 2}
    (hx : x ∈ centeredBox M) : FiniteWired.inBox M x := (mem_centeredBox.mp hx)

private theorem stencil_inBox {N r M : ℕ} {v : Site 2} (hv : FiniteWired.inBox r v)
    (hrM : r ≤ M) (hMN : M + 1 ≤ N) :
    ∀ e ∈ edgesAt {v} ∪ (edgesAt (centeredBox M)).image primalOf, ∀ z ∈ e.val,
      FiniteWired.inBox N z := by
  intro e he z hz
  apply WiredBoxCopies.inBox_mono hMN
  rcases Finset.mem_union.mp he with he | he
  · apply (edge_and_primal_vertices_inBox_succ (W := {v}) (M := M) ?_ he).1 z hz
    intro u hu
    rw [Finset.mem_singleton.mp hu]
    exact WiredBoxCopies.inBox_mono hrM hv
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    exact (edge_and_primal_vertices_inBox_succ (fun x hx => inBox_of_mem_centeredBox hx) hf).2 z hz

private theorem ball_subset_centeredBox {r M : ℕ} {v : Site 2} (hv : FiniteWired.inBox r v)
    (hrM : r + 2 ≤ M) (j : Fin 2 × Bool) :
    BarlowMasson.euclideanBall
      ((dualBaseInv (incidentBase v j)).1 + unit (dualBaseInv (incidentBase v j)).2)
      (((M : ℝ) - r) / 2) ⊆ (centeredBox M : Set (Site 2)) := by
  intro z hz
  let p := incidentBase v j
  have hp : (dualBaseInv p).1 + unit (dualBaseInv p).2 = p.1 := by
    simp only [dualBaseInv, sub_add_cancel]
  change BarlowMasson.euclideanDistance ((dualBaseInv p).1 + unit (dualBaseInv p).2) z ≤ _ at hz
  rw [hp] at hz
  apply Finset.mem_coe.mpr
  apply mem_centeredBox.mpr
  intro i
  have hdist := (BarlowMasson.coordinate_abs_le_euclideanDistance p.1 z i).trans hz
  obtain ⟨hz₀, hz₁⟩ := abs_le.mp hdist
  have hdiff₀ : (v i : ℝ) - 1 ≤ (p.1 i : ℝ) := by
    have h : v i - 1 ≤ p.1 i := by
      dsimp [p, incidentBase]
      split
      · rw [Pi.sub_apply]
        have hu := (unit_bounds i j.1).2
        omega
      · omega
    exact_mod_cast h
  have hdiff₁ : (p.1 i : ℝ) ≤ v i := by
    have h : p.1 i ≤ v i := by
      dsimp [p, incidentBase]
      split
      · rw [Pi.sub_apply]
        have hu := (unit_bounds i j.1).1
        omega
      · omega
    exact_mod_cast h
  have h₀ : -(r : ℝ) ≤ v i := by exact_mod_cast (hv i).1
  have h₁ : (v i : ℝ) ≤ r := by exact_mod_cast (hv i).2
  have hgap : (r : ℝ) + 2 ≤ M := by exact_mod_cast hrM
  push_cast at hz₀ hz₁
  exact ⟨by exact_mod_cast (show -(M : ℝ) ≤ z i by linarith),
    by exact_mod_cast (show (z i : ℝ) ≤ M by linarith)⟩

/-- The probability of escape from a fixed interior box is bounded uniformly
over all wired outer volumes containing its one-site buffer. -/
theorem finite_past_escape_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (r M N : ℕ), r + 2 ≤ M → M + 1 ≤ N →
      ∀ v : Site 2, v ∈ boxSites r →
      (WiredTrees.law N).real (finitePastEvent v (boxSites M) N)ᶜ ≤
        C * ((M : ℝ) - (r : ℝ)) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨C₀, hC₀, htail⟩ := tightEvent_tail
  let a : ℝ := -(1 / 3 : ℝ)
  refine ⟨C₀ / (2 : ℝ) ^ a, div_pos hC₀ (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro r M N hrM hMN v hv
  have hvr := (mem_box_sites r v).mp hv
  have hvN := WiredBoxCopies.inBox_mono (show r ≤ N by omega) hvr
  have hnb (z : Site 2) (hz : (lattice 2).Adj v z) : z ∈ boxSites N :=
    (mem_box_sites N z).mpr
      (WiredBoxCopies.inBox_mono (show r + 1 ≤ N by omega) (inBox_succ_of_adjacent r v z hvr hz))
  have hbox (z : Site 2) (h0 : |z 0| ≤ M) (h1 : |z 1| ≤ M)
      (w : Site 2) (hw : (lattice 2).Adj z w) : w ∈ boxSites N := by
    apply (mem_box_sites N w).mpr
    apply WiredBoxCopies.inBox_mono hMN
    apply inBox_succ_of_adjacent M z w ?_ hw
    intro i
    fin_cases i
    · exact abs_le.mp h0
    · exact abs_le.mp h1
  have hpast := finitePastEvent_compl_le_tightEvent hvN M hnb hbox
  have hdom := finiteLaw_tightEvent_le N v (centeredBox M)
    (stencil_inBox hvr (show r ≤ M by omega) hMN)
  have hgap : (r : ℝ) + 2 ≤ M := by exact_mod_cast hrM
  calc
    (WiredTrees.law N).real (finitePastEvent v (boxSites M) N)ᶜ ≤
        (squareLatticeUST : Measure EdgeField).real (tightEvent v (centeredBox M)) :=
      ENNReal.toReal_mono (by finiteness) (hpast.trans hdom)
    _ ≤ C₀ * (((M : ℝ) - (r : ℝ)) / 2) ^ a :=
      htail v _ _ (by linarith) (ball_subset_centeredBox hvr hrM)
    _ = (C₀ / (2 : ℝ) ^ a) * ((M : ℝ) - (r : ℝ)) ^ (-(1 / 3 : ℝ)) := by
      rw [Real.div_rpow (by linarith only [hgap]) (by norm_num)]
      dsimp [a]
      ring

end FiniteAvalanches.Trees.Lattice.PastTail
