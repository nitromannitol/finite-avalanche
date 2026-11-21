import FiniteAvalanches.Electrical.Geometry.PhysicalFaceStar
import FiniteAvalanches.Electrical.Geometry.PolarStream
import FiniteAvalanches.Electrical.Geometry.Angular
import FiniteAvalanches.External.TwoPoleTopology
import FiniteAvalanches.Electrical.Plane.UnitBoundary
import FiniteAvalanches.Electrical.Plane.ZeroSegments
import FiniteAvalanches.Electrical.Geometry.PhysicalTilingStream
import Mathlib.Data.List.Nodup

/-! Rises along linked forward paths of balanced finite directed graphs, and vertical segments
in the triple dilation of a square. -/
set_option autoImplicit false
namespace FiniteAvalanches.Electrical.PhysicalSharpRange
open StatementGeometry BSST Plane
open scoped Classical BigOperators
noncomputable section

private def append {W I : Type*} {a b : I → W} {u v w : W}
    (p : ForwardPath a b u v) (q : ForwardPath a b v w) : ForwardPath a b u w :=
  match p with
  | .nil _ => q
  | .cons e p => .cons e (append p q)

/-- Balanced copied unit incidence makes every weak link traversable forwards.
The reachable-set cut, rather than an assumed Euler traversal, proves this. -/
theorem balanced_linked_forwardPath {W I : Type*} [Fintype W] [Fintype I]
    (a b : I → W) (hbal : ∀ z, unitBoundary a b Finset.univ z = 0)
    (u v : W)
    (hlink : Relation.ReflTransGen
      (fun z w => ∃ e : I, z ∈ ({a e,b e} : Set W) ∧ w ∈ ({a e,b e} : Set W)) u v) :
    Nonempty (ForwardPath a b u v) := by
  let R : W → W → Prop := fun z w => ∃ e : I, z = a e ∧ w = b e
  let C : W → Prop := fun z => Relation.ReflTransGen R u z
  let H : W → ℝ := fun z => if C z then 1 else 0
  have hfwd (e : I) (ha : C (a e)) : C (b e) :=
    ha.tail ⟨e,rfl,rfl⟩
  have hsum : (∑ e, (H (a e)-H (b e))) = 0 := by
    have h := sum_mul_unitBoundary a b Finset.univ H
    simpa only [hbal,mul_zero,Finset.sum_const_zero] using h.symm
  have hnonpos (e : I) : H (a e)-H (b e) ≤ 0 := by
    by_cases ha : C (a e)
    · simp [H,ha,hfwd e ha]
    · by_cases hb : C (b e) <;> simp [H,ha,hb]
  have hback (e : I) (hb : C (b e)) : C (a e) := by
    by_contra ha
    have ht : H (a e)-H (b e) = -1 := by simp [H,ha,hb]
    have hle := Finset.single_le_sum
      (s := Finset.univ) (f := fun j : I => -(H (a j)-H (b j)))
      (fun j _ => neg_nonneg.mpr (hnonpos j)) (Finset.mem_univ e)
    rw [Finset.sum_neg_distrib,hsum,neg_zero,ht] at hle
    norm_num at hle
  have hr : C v := by
    induction hlink with
    | refl => exact Relation.ReflTransGen.refl
    | @tail w z h hz ih =>
      obtain ⟨e,hw,hz⟩ := hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw hz
      rcases hw with rfl | rfl <;> rcases hz with rfl | rfl
      · exact ih
      · exact hfwd e ih
      · exact hback e ih
      · exact ih
  change Relation.ReflTransGen R u v at hr
  clear hlink
  induction hr with
  | refl => exact ⟨.nil _⟩
  | @tail w z h hz ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨e,rfl,rfl⟩ := hz
    exact ⟨append p (.cons e (.nil _))⟩

private theorem suffix_at_copy {W I : Type*} {a b : I → W} {u v : W}
    (p : ForwardPath a b u v) :
    ∀ e, e ∈ p.edges → ∃ q : ForwardPath a b (a e) v, q.edges.Sublist p.edges := by
  induction p with
  | nil => intro e he; exact (List.not_mem_nil he).elim
  | cons d p ih =>
    intro e he
    rcases List.mem_cons.mp he with he | he
    · subst e
      exact ⟨.cons d p,List.Sublist.refl _⟩
    · obtain ⟨q,hq⟩ := ih e he
      exact ⟨q,List.sublist_cons_of_sublist d hq⟩

/-- Erase repeated original IDs without changing either endpoint or direction. -/
private theorem erase_repeated_copies {W I : Type*} {a b : I → W} {u v : W}
    (p : ForwardPath a b u v) :
    ∃ q : ForwardPath a b u v, q.edges.Nodup ∧ q.edges.Sublist p.edges := by
  induction p with
  | nil => exact ⟨.nil _,List.nodup_nil,List.Sublist.refl _⟩
  | cons e p ih =>
    obtain ⟨q,hq,hsub⟩ := ih
    by_cases he : e ∈ q.edges
    · obtain ⟨r,hr⟩ := suffix_at_copy q e he
      exact ⟨r,hq.sublist hr,List.sublist_cons_of_sublist e (hr.trans hsub)⟩
    · exact ⟨.cons e q,List.nodup_cons.mpr ⟨he,hq⟩,hsub.cons_cons e⟩

private theorem path_increment_sum {W I : Type*} {a b : I → W}
    (f : W → ℝ) {u v : W} (p : ForwardPath a b u v) :
    (p.edges.map (fun e => f (b e)-f (a e))).sum = f v-f u := by
  induction p with
  | nil => simp [ForwardPath.edges]
  | cons e p ih =>
    simp only [ForwardPath.edges,List.map_cons,List.sum_cons,ih]
    ring

/-- The rise between linked vertices is at most HALF the total absolute copy
variation on a balanced finite directed graph. Loops and parallel IDs are retained. -/
theorem balanced_linked_rise_le_half_variation {W I : Type*} [Fintype W] [Fintype I]
    (a b : I → W) (hbal : ∀ z, unitBoundary a b Finset.univ z = 0)
    (f : W → ℝ) (u v : W)
    (hlink : Relation.ReflTransGen
      (fun z w => ∃ e : I, z ∈ ({a e,b e} : Set W) ∧ w ∈ ({a e,b e} : Set W)) u v) :
    2*(f v-f u) ≤ ∑ e, |f (b e)-f (a e)| := by
  obtain ⟨p⟩ := balanced_linked_forwardPath a b hbal u v hlink
  obtain ⟨q,hnd,_⟩ := erase_repeated_copies p
  have ht : (∑ e ∈ q.edges.toFinset, (f (b e)-f (a e))) = f v-f u := by
    rw [List.sum_toFinset _ hnd]
    exact path_increment_sum f q
  have hbudget : f v-f u ≤ ∑ e, max (f (b e)-f (a e)) 0 := by
    calc
      _ = ∑ e ∈ q.edges.toFinset, (f (b e)-f (a e)) := ht.symm
      _ ≤ ∑ e ∈ q.edges.toFinset, max (f (b e)-f (a e)) 0 :=
        Finset.sum_le_sum (fun e _ => le_max_left _ _)
      _ ≤ ∑ e, max (f (b e)-f (a e)) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun e _ _ => le_max_right _ _)
  have hz : (∑ e, (f (b e)-f (a e))) = 0 := by
    have h := sum_mul_unitBoundary a b Finset.univ f
    simp only [hbal,mul_zero,Finset.sum_const_zero] at h
    rw [Finset.sum_sub_distrib] at h ⊢
    linarith only [h]
  have habs (t : ℝ) : |t| = 2*max t 0-t := by
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht,max_eq_left ht]
      ring
    · rw [abs_of_neg (lt_of_not_ge ht),max_eq_right (le_of_not_ge ht)]
      ring
  have hsum : (∑ e, |f (b e)-f (a e)|) =
      2*(∑ e, max (f (b e)-f (a e)) 0) := by
    simp_rw [habs]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hz,sub_zero]
  rw [hsum]
  linarith only [hbudget]

/-- The sharp incident span gives exactly the source's concentric3Q containment,
including a zero-side square, from literal side containment. -/
theorem vertical_segment_subset_triple_dilate (Q : Geometry.Square) (v L H : ℝ)
    (hv : v = Q.x ∨ v = Q.x+Q.side)
    (hL : L ≤ Q.y) (hH : Q.y+Q.side ≤ H)
    (hspan : H-L ≤ 2*Q.side) :
    ({v} ×ˢ Set.Icc L H : Set (ℝ × ℝ)) ⊆
      (Q.dilate 3 (by norm_num)).carrier := by
  intro z hz
  have hzv : z.1 = v := Set.mem_singleton_iff.mp hz.1
  have hs := Q.side_nonneg
  change (Q.x-(3-1)*Q.side/2 ≤ z.1 ∧
      z.1 ≤ Q.x-(3-1)*Q.side/2+3*Q.side) ∧
    (Q.y-(3-1)*Q.side/2 ≤ z.2 ∧
      z.2 ≤ Q.y-(3-1)*Q.side/2+3*Q.side)
  rw [hzv]
  rcases hv with rfl | rfl <;>
    exact ⟨⟨by linarith,by linarith⟩,
      ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩

end
end FiniteAvalanches.Electrical.PhysicalSharpRange
