module

-- Source only. Sum only the actual two-spoke carrier of each anchor.
public import TrueFourCycleAdjacentOpenWedgeFold
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

def adjacentOpenSignedStarPullback {n : ℕ} (H : Fin n→Finset (Fin n))
    (A : (v : Fin n)→H v→H v→ℝ) (openPair : Fin n→Fin n→Prop)
    (w : AdjacentWedgeKey n) : ℝ :=
  if h : w.a∈H w.v ∧ w.c∈H w.v ∧ openPair w.a w.c then
    A w.v ⟨w.a,h.1⟩ ⟨w.c,h.2.1⟩ else 0

/-- Both forbidden endpoint diagonals and missing spokes are masked
after the common signed sum has been grouped at each physical pair.
Neither n² padding nor symmetry of the common matrix is used. -/
theorem adjacent_open_signed_star_pullback_total {n : ℕ}
    (H : Fin n→Finset (Fin n)) (A : (v : Fin n)→H v→H v→ℝ)
    (openPair : Fin n→Fin n→Prop) :
    (∑ w : AdjacentWedgeKey n,|adjacentOpenSignedStarPullback H A openPair w|)≤
      ∑ v : Fin n,∑ a : H v,∑ c : H v,|A v a c| := by
  let K := adjacentOpenSignedStarPullback H A openPair
  let B (v a c : Fin n) : ℝ := if h : a∈H v ∧ c∈H v then
    |A v ⟨a,h.1⟩ ⟨c,h.2⟩| else 0
  have hB (v a c : Fin n) : 0≤B v a c := by
    unfold B
    split
    · exact abs_nonneg _
    · exact le_rfl
  have hP (v a c : Fin n) : adjacentOpenDenseWedge (fun w=>|K w|) v a c≤B v a c := by
    unfold adjacentOpenDenseWedge
    split
    · rename_i hW
      by_cases h : a∈H v ∧ c∈H v ∧ openPair a c
      · change |(if hh : a∈H v ∧ c∈H v ∧ openPair a c then
          A v ⟨a,hh.1⟩ ⟨c,hh.2.1⟩ else 0)| ≤ B v a c
        rw [dite_eq_left h]
        unfold B
        rw [dite_eq_left ⟨h.1,h.2.1⟩]
      · change |(if hh : a∈H v ∧ c∈H v ∧ openPair a c then
          A v ⟨a,hh.1⟩ ⟨c,hh.2.1⟩ else 0)| ≤ B v a c
        rw [dite_eq_right h,abs_zero]
        exact hB v a c
    · exact hB v a c
  have hFold (v : Fin n) :
      (∑ a : Fin n,∑ c : Fin n,B v a c) = ∑ a : H v,∑ c : H v,|A v a c| := by
    have hInner (a : Fin n) : (∑ c : Fin n,B v a c)=
        if ha : a∈H v then ∑ c : H v,|A v ⟨a,ha⟩ c| else 0 := by
      by_cases ha : a∈H v
      · rw [dite_eq_left ha]
        have h := Fintype.sum_subtype_add_sum_subtype (fun c=>c∈H v) (B v a)
        have hOne : (∑ c : H v,B v a c.val)=∑ c : H v,|A v ⟨a,ha⟩ c| := by
          apply Finset.sum_congr rfl
          intro c _
          unfold B
          rw [dite_eq_left ⟨ha,c.property⟩]
        have hZero : (∑ c : {c // c∉H v},B v a c.val)=0 := by
          apply Finset.sum_eq_zero
          intro c _
          unfold B
          rw [dite_eq_right (fun h=>c.property h.2)]
        rw [Subsingleton.elim (Subtype.fintype (fun c => c∈H v)) (Finset.Subtype.fintype (H v)),hOne,hZero,add_zero] at h
        exact h.symm
      · rw [dite_eq_right ha]
        apply Finset.sum_eq_zero
        intro c _
        unfold B
        rw [dite_eq_right (fun h=>ha h.1)]
    simp_rw [hInner]
    let f (a : Fin n) : ℝ := if ha : a∈H v then ∑ c : H v,|A v ⟨a,ha⟩ c| else 0
    have h := Fintype.sum_subtype_add_sum_subtype (fun a=>a∈H v) f
    have hOne : (∑ a : H v,f a.val)=∑ a : H v,∑ c : H v,|A v a c| := by
      apply Finset.sum_congr rfl
      intro a _
      unfold f
      rw [dite_eq_left a.property]
    have hZero : (∑ a : {a // a∉H v},f a.val)=0 := by
      apply Finset.sum_eq_zero
      intro a _
      unfold f
      rw [dite_eq_right a.property]
    rw [Subsingleton.elim (Subtype.fintype (fun a => a∈H v)) (Finset.Subtype.fintype (H v)),hOne,hZero,add_zero] at h
    exact h.symm
  change (∑ w : AdjacentWedgeKey n,|K w|) ≤ _
  rw [adjacent_open_dense_wedge_fold]
  exact (Finset.sum_le_sum (fun v _=>Finset.sum_le_sum (fun a _=>
    Finset.sum_le_sum (fun c _=>hP v a c)))).trans_eq (Finset.sum_congr rfl (fun v _=>hFold v))

#print axioms adjacent_open_signed_star_pullback_total
end
end JSP960.TrueFourCycle
