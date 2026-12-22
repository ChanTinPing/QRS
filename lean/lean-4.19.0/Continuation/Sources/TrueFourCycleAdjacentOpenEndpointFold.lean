module

-- Source-only: fix one observed passive edge endpoint before summing over anchors.
public import TrueFourCycleAdjacentOpenWedgeFold
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

theorem adjacent_open_right_endpoint_fold {n : ℕ} (F : AdjacentWedgeKey n→ℝ) (c : Fin n) :
    (∑ w : AdjacentWedgeKey n,if w.c=c then F w else 0) =
      ∑ v : Fin n,∑ a : Fin n,adjacentOpenDenseWedge F v a c := by
  classical
  rw [adjacent_open_dense_wedge_fold]
  have h (v a x : Fin n) :
      adjacentOpenDenseWedge (fun w=>if w.c=c then F w else 0) v a x=
        if x=c then adjacentOpenDenseWedge F v a c else 0 := by
    by_cases hx : x=c
    · subst x
      simp [adjacentOpenDenseWedge,AdjacentWedgeKey.c]
    · by_cases hD : v≠a ∧ v≠x ∧ a≠x
      · simp [adjacentOpenDenseWedge,AdjacentWedgeKey.c,hx,hD]
      · simp [adjacentOpenDenseWedge,hx,hD]
  simp_rw [h]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single c]
  · simp
  · intro x _ hx
    rw [ite_eq_right hx]
  · simp

theorem adjacent_open_left_endpoint_fold {n : ℕ} (F : AdjacentWedgeKey n→ℝ) (a : Fin n) :
    (∑ w : AdjacentWedgeKey n,if w.a=a then F w else 0) =
      ∑ v : Fin n,∑ c : Fin n,adjacentOpenDenseWedge F v a c := by
  classical
  rw [adjacent_open_dense_wedge_fold]
  have h (v x c : Fin n) :
      adjacentOpenDenseWedge (fun w=>if w.a=a then F w else 0) v x c=
        if x=a then adjacentOpenDenseWedge F v a c else 0 := by
    by_cases hx : x=a
    · subst x
      simp [adjacentOpenDenseWedge,AdjacentWedgeKey.a]
    · by_cases hD : v≠x ∧ v≠c ∧ x≠c
      · simp [adjacentOpenDenseWedge,AdjacentWedgeKey.a,hx,hD]
      · simp [adjacentOpenDenseWedge,hx,hD]
  simp_rw [h]
  apply Finset.sum_congr rfl
  intro v _
  have hS (x : Fin n) :
      (∑ c : Fin n,if x=a then adjacentOpenDenseWedge F v a c else 0) =
        if x=a then ∑ c : Fin n,adjacentOpenDenseWedge F v a c else 0 := by
    by_cases hx : x=a <;> simp [hx]
  simp_rw [hS]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    rw [ite_eq_right hx]
  · simp

/-- This bound charges only anchors with a real spoke to the fixed
observed endpoint. In the passive fold its input is the unsigned
restricted free row, not the much weaker global signed mass. -/
theorem adjacent_open_fixed_right_anchors {n : ℕ} (F : AdjacentWedgeKey n→ℝ)
    (H : Fin n→Finset (Fin n)) (hSym : ∀ v c,c∈H v ↔ v∈H c)
    (c : Fin n) (D R : ℝ) (hD : ((H c).card:ℝ)≤D) (hR : 0≤R)
    (hZero : ∀ w,w.c∉H w.v→F w=0)
    (hRow : ∀ v,c∈H v→(∑ a : Fin n,adjacentOpenDenseWedge F v a c)≤R) :
    (∑ w : AdjacentWedgeKey n,if w.c=c then F w else 0)≤D*R := by
  classical
  rw [adjacent_open_right_endpoint_fold]
  calc
    _≤∑ v : Fin n,if v∈H c then R else 0 := by
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : v∈H c
      · rw [ite_eq_left hv]
        exact hRow v ((hSym v c).mpr hv)
      · rw [ite_eq_right hv]
        have hcv : c∉H v := fun hh=>hv ((hSym v c).mp hh)
        have h (a : Fin n) : adjacentOpenDenseWedge F v a c=0 := by
          unfold adjacentOpenDenseWedge
          split
          · exact hZero _ hcv
          · rfl
        simp only [h,Finset.sum_const_zero,le_refl]
    _=((H c).card:ℝ)*R := by
      rw [←Finset.sum_filter,Finset.filter_univ_mem]
      simp [Finset.sum_const,nsmul_eq_mul]
    _≤_ := mul_le_mul_of_nonneg_right hD hR

#print axioms adjacent_open_right_endpoint_fold
#print axioms adjacent_open_left_endpoint_fold
#print axioms adjacent_open_fixed_right_anchors
end
end JSP960.TrueFourCycle
