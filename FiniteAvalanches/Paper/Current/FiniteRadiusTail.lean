import CurrentMean.Supplier
import FiniteAvalanches.Probability.CurrentMainScale
import FiniteAvalanches.Sandpile.SourceCounting.CurrentTailErrors
import FiniteAvalanches.Sandpile.SourceCounting.RadiusReduction
import FiniteAvalanches.Trees.Lattice.FinitePastTail

/-! The avalanche radius has a logarithmic tail uniformly in the wired box. -/

set_option autoImplicit false

namespace FiniteAvalanches.Paper.Current

open LatticeProb MeasureTheory Filter FiniteAvalanches.Sandpile
open FiniteAvalanches.Sandpile.Waves FiniteAvalanches.Sandpile.SourceCounting
open FiniteAvalanches.Sandpile.Components
open FiniteAvalanches.Trees.Lattice FiniteAvalanches.Trees.Lattice.PastTail
open FiniteAvalanches.Trees.Lattice.CurrentPastCylinder
open TreeMeasurability11.CurrentDomain CurrentTailErrors CurrentPastVertices
open scoped Classical BigOperators

private theorem finite_origin_radius_le_box {N : ℕ} (η : FiniteWired.Recurrent N) :
    finiteAvalancheRadius (origin N) η ≤ N := by
  by_contra hgt
  obtain ⟨w, hw, h₀⟩ := (finite_origin_radius_gt_iff_leaves η N).mp (Nat.lt_of_not_ge hgt)
  exact h₀ (list_counts_support_subset hw.1)

private theorem finite_origin_radius_tail_nat :
    ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ, 0 < C ∧ ∀ N M : ℕ,
      (FiniteWired.law N).real {η | M < finiteAvalancheRadius (origin N) η} ≤
        C * Real.log ((M : ℝ) + 2) ^ (-a) := by
  obtain ⟨a, C, ha, hreciprocal⟩ := CurrentMean.uniform_source_reciprocal_bound
  obtain ⟨E, hE, hpast⟩ := finite_past_escape_uniform
  let B : ℝ := max C 0 * (12 : ℝ) ^ a + (3 * E) * (2 : ℝ) ^ (1 / 3 : ℝ)
  have hB : 0 < B := by dsimp [B]; positivity
  have heventual : ∀ᶠ M : ℕ in atTop, ∀ N : ℕ,
      (FiniteWired.law N).real {η | M < finiteAvalancheRadius (origin N) η} ≤
        B * Real.log ((M : ℝ) + 2) ^ (-a) := by
    filter_upwards [ConditioningMain.CurrentScale.literal_sixth_root_scale a ha] with M hscale
    let r : ℕ := ⌊(M : ℝ) ^ (1 / 6 : ℝ)⌋₊
    obtain ⟨hr, hrM, hlog, herror⟩ := hscale
    intro N
    by_cases hNM : N ≤ M
    · have hempty : {η : FiniteWired.Recurrent N | M < finiteAvalancheRadius (origin N) η} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun η hη =>
          (not_lt_of_ge ((finite_origin_radius_le_box η).trans hNM)) hη
      rw [hempty]
      rw [measureReal_empty]
      have hlog : 0 ≤ Real.log ((M : ℝ) + 2) :=
        Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) M; linarith)
      exact mul_nonneg hB.le (Real.rpow_nonneg hlog _)
    have hMN : M + 1 ≤ N := by omega
    have hrN : r ≤ N := by omega
    have hbound := finite_origin_radius_probability_le hr hrN (M := M)
    have hmean :
        (∫ t, WiredTrees.reciprocal N (markedVertices (activeMarks N r))
          (marked_vertices_nonempty _ (source_mem_activeMarks N r)) t ∂WiredTrees.law N) =
        ∫ t, sourceFiniteReciprocal N (sourceMarks r) (Finset.insert_nonempty _ _)
          (fun _ hx => sourceMarks_inBox hr hrN hx) t ∂WiredTrees.law N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => (Source.finite_reciprocal_eq_finiteZN hr hrN t).trans
        (sourceFiniteReciprocal_eq_auxiliary N _ _ _ t).symm
    rw [hmean] at hbound
    have hsum :
        (∑ x ∈ sourceVertices r, (WiredTrees.law N).real (finitePastEvent x (boxSites M) N)ᶜ) ≤
        (3 * E) * (r : ℝ) * ((M : ℝ) - (r : ℝ)) ^ (-(1 / 3 : ℝ)) := by
      calc
        _ ≤ ∑ _x ∈ sourceVertices r, E * ((M : ℝ) - (r : ℝ)) ^ (-(1 / 3 : ℝ)) :=
          Finset.sum_le_sum fun x hx => hpast r M N hrM hMN x (sourceVertices_subset_box r hr hx)
        _ = ((r : ℝ) + 4) * (E * ((M : ℝ) - (r : ℝ)) ^ (-(1 / 3 : ℝ))) := by
          rw [Finset.sum_const, card_sourceVertices r hr]
          simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
        _ ≤ (3 * (r : ℝ)) * (E * ((M : ℝ) - (r : ℝ)) ^ (-(1 / 3 : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hE.le (Real.rpow_nonneg ?_ _))
          · have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
            linarith
          · exact sub_nonneg.mpr (by exact_mod_cast (show r ≤ M by omega))
        _ = (3 * E) * (r : ℝ) * ((M : ℝ) - (r : ℝ)) ^ (-(1 / 3 : ℝ)) := by ring
    have hlogr : 0 ≤ Real.log ((r : ℝ) + 2) ^ (-a) :=
      Real.rpow_nonneg (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) r; linarith)) _
    calc
      _ ≤ C * Real.log ((r : ℝ) + 2) ^ (-a) +
          (3 * E) * (r : ℝ) * ((M : ℝ) - (r : ℝ)) ^ (-(1 / 3 : ℝ)) :=
        hbound.trans (add_le_add (hreciprocal r hr N hrN)
          ((source_edge_error_sum_le_vertex_past_sum N r M hr hrN).trans hsum))
      _ ≤ max C 0 * ((12 : ℝ) ^ a * Real.log ((M : ℝ) + 2) ^ (-a)) +
          (3 * E) * ((2 : ℝ) ^ (1 / 3 : ℝ) * Real.log ((M : ℝ) + 2) ^ (-a)) := by
        rw [mul_assoc (3 * E)]
        exact add_le_add
          ((mul_le_mul_of_nonneg_right (le_max_left C 0) hlogr).trans
            (mul_le_mul_of_nonneg_left hlog (le_max_right C 0)))
          (mul_le_mul_of_nonneg_left herror (by positivity))
      _ = _ := by dsimp [B]; ring
  obtain ⟨K, hK⟩ := eventually_atTop.mp heventual
  let A : ℝ := B + Real.log ((K : ℝ) + 2) ^ a
  have hA : 0 < A := by
    dsimp [A]
    have hlogK : 0 ≤ Real.log ((K : ℝ) + 2) :=
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) K; linarith)
    exact add_pos_of_pos_of_nonneg hB (Real.rpow_nonneg hlogK _)
  refine ⟨a, ha, A, hA, fun N M => ?_⟩
  have hlogM : 0 < Real.log ((M : ℝ) + 2) :=
    Real.log_pos (by have := Nat.cast_nonneg (α := ℝ) M; linarith)
  have hlogK : 0 < Real.log ((K : ℝ) + 2) :=
    Real.log_pos (by have := Nat.cast_nonneg (α := ℝ) K; linarith)
  have hpower := Real.rpow_nonneg hlogM.le (-a)
  by_cases hlarge : K ≤ M
  · exact (hK M hlarge N).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.rpow_nonneg hlogK.le _)) hpower)
  · have hlog_le : Real.log ((M : ℝ) + 2) ^ a ≤ Real.log ((K : ℝ) + 2) ^ a := by
      apply Real.rpow_le_rpow hlogM.le _ ha.le
      apply Real.log_le_log (by positivity)
      have hMK : (M : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.le_of_not_ge hlarge)
      linarith only [hMK]
    calc
      _ ≤ 1 := ENNReal.toReal_mono (by norm_num) (prob_le_one (μ := FiniteWired.law N))
      _ = Real.log ((M : ℝ) + 2) ^ a * Real.log ((M : ℝ) + 2) ^ (-a) := by
        rw [← Real.rpow_add hlogM, add_neg_cancel, Real.rpow_zero]
      _ ≤ Real.log ((K : ℝ) + 2) ^ a * Real.log ((M : ℝ) + 2) ^ (-a) :=
        mul_le_mul_of_nonneg_right hlog_le hpower
      _ ≤ A * Real.log ((M : ℝ) + 2) ^ (-a) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) hpower

/-- The entire avalanche in the uniform recurrent law of each wired box has
one logarithmic tail bound, with the exponent and constant independent of the box. -/
theorem finite_origin_radius_tail :
    ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (R : ℝ), 0 ≤ R →
      (FiniteWired.law N).real {η | R < (finiteAvalancheRadius (origin N) η : ℝ)} ≤
        C * Real.log (R + 2) ^ (-a) := by
  obtain ⟨a, ha, C, hC, htail⟩ := finite_origin_radius_tail_nat
  refine ⟨a, ha, C * (2 : ℝ) ^ a, by positivity, ?_⟩
  intro N R hR
  let M : ℕ := ⌊R⌋₊
  have hevent : {η : FiniteWired.Recurrent N | R < (finiteAvalancheRadius (origin N) η : ℝ)} =
      {η | M < finiteAvalancheRadius (origin N) η} := by
    ext η
    exact (Nat.floor_lt hR).symm
  have hlogR : 0 < Real.log (R + 2) := Real.log_pos (by linarith)
  have hshift : Real.log (R + 2) ≤ 2 * Real.log ((M : ℝ) + 2) := by
    have hfloor : R < (M : ℝ) + 1 := Nat.lt_floor_add_one R
    have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
    have hlog := Real.log_le_log (show 0 < R + 2 by linarith)
      (show R + 2 ≤ ((M : ℝ) + 2) ^ (2 : ℕ) by nlinarith)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hlog
  have hcompare := Real.rpow_le_rpow_of_nonpos
    (show 0 < Real.log (R + 2) / 2 by positivity)
    (show Real.log (R + 2) / 2 ≤ Real.log ((M : ℝ) + 2) by linarith only [hshift])
    (neg_nonpos.mpr ha.le)
  rw [Real.div_rpow hlogR.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) a,
    div_inv_eq_mul] at hcompare
  rw [hevent]
  exact (htail N M).trans (by
    calc
      _ ≤ C * (Real.log (R + 2) ^ (-a) * (2 : ℝ) ^ a) :=
        mul_le_mul_of_nonneg_left hcompare hC.le
      _ = _ := by ring)

end FiniteAvalanches.Paper.Current
