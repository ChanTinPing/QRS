module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleAdjacentWedgeKeys
public import TrueFourCycleAdjacentGroupedBridge
public import TrueFourCycleNaturalMeanDecomposition
@[expose] public section

/-! Explicit cycleFold reindexing. A deterministic ordered wedge and
a fourth vertex distinct from its three labels enumerate the same
terms as the originally ordered four-rim expression. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity.SameM
open scoped BigOperators
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

theorem in_open_wedge_fourth_iff {V : Type*} [Fintype V] [DecidableEq V]
    (a v c d : V) :
    d∈openWedgeFourthLabels v a c ↔ d≠v ∧ d≠a ∧ d≠c := by
  simp only [openWedgeFourthLabels,Finset.mem_erase,Finset.mem_univ,and_true]
  tauto

theorem distinct_cycle_iff_wedge_and_fourth {V : Type*} [Fintype V] [DecidableEq V]
    (a v c d : V) :
    distinctCycle a v c d ↔ (v≠a ∧ v≠c ∧ a≠c) ∧
      d∈openWedgeFourthLabels v a c := by
  rw [in_open_wedge_fourth_iff]
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩
    exact ⟨⟨h1.symm,h4,h2⟩,h5.symm,h3.symm,h6.symm⟩
  · rintro ⟨⟨h1,h2,h3⟩,h4,h5,h6⟩
    exact ⟨h1.symm,h3,h5.symm,h2,h4.symm,h6.symm⟩

theorem cycle_fold_eq_adjacent_key_fourths {n : ℕ} (F : Fin n→Fin n→Fin n→Fin n→ℝ) :
    cycleFold F=∑ w : AdjacentWedgeKey n,∑ d∈openWedgeFourthLabels w.v w.a w.c,F w.a w.v w.c d := by
  classical
  let f (w : Fin n×(Fin n×Fin n)) :=
    ∑ d∈openWedgeFourthLabels w.1 w.2.1 w.2.2,F w.2.1 w.1 w.2.2 d
  let p (w : Fin n×(Fin n×Fin n)) := w.1≠w.2.1∧w.1≠w.2.2∧w.2.1≠w.2.2
  have hKeys : (∑ w : AdjacentWedgeKey n,∑ d∈openWedgeFourthLabels w.v w.a w.c,F w.a w.v w.c d) =
      ∑ w : {w // p w},f w.val := by
    let E : {w // p w} ≃ AdjacentWedgeKey n := Equiv.refl _
    exact (Equiv.sum_comp E (fun w => ∑ d∈openWedgeFourthLabels w.v w.a w.c,F w.a w.v w.c d)).symm
  rw [hKeys]
  have hSub : (∑ w : {w // p w},f w.val) = ∑ w ∈ Finset.univ.filter p,f w :=
    (Finset.sum_subtype _ (fun w=>by simp) f).symm
  rw [hSub,Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  unfold cycleFold
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : v≠a ∧ v≠c ∧ a≠c
  · simp only [ite_eq_left h,f]
    rw [←Finset.sum_filter]
    apply Finset.sum_congr
    · ext d
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      rw [distinct_cycle_iff_wedge_and_fourth]
      exact and_iff_right h
    · intro d hd
      rfl
  · simp only [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro d _
    have hh : ¬distinctCycle a v c d := fun hd=>h ((distinct_cycle_iff_wedge_and_fourth ..).mp hd).1
    simp [hh]

/-- Once the fixed-rim comparison has been made, its four rotations
have exactly the same cycleFold, not merely an upper-bound relation. -/
theorem cycle_fold_four_adjacent_rotations {V : Type*} [Fintype V] [DecidableEq V]
    (F : V→V→V→V→ℝ) :
    cycleFold (fun a b c d=>F a b c d+F b c d a+F c d a b+F d a b c)=4*cycleFold F := by
  rw [cycleFold_add,cycleFold_add,cycleFold_add]
  have h1 := cycleFold_rotate F
  have h2 := cycleFold_rotate (fun a b c d=>F b c d a)
  have h3 := cycleFold_rotate (fun a b c d=>F c d a b)
  linarith only [h1,h2,h3]

end
end JSP960.TrueFourCycle
