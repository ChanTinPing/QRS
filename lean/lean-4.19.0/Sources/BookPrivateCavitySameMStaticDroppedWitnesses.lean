module

public import BookPrivateCavitySameMStaticActualSampleVariance
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

noncomputable def reducedCodegree (A : V→V→Bool) (x y : V) : ℝ :=
  ∑ z,if z≠x ∧ z≠y then edgeWeight A x z*edgeWeight A y z else 0

noncomputable def droppedRootWitnesses (row : I→Bool→V→Bool) (i : I) (x y : V) : ℝ :=
  ∑ j : I, if j=i then 0 else ∑ b : Bool,
    (if row j b x then (1:ℝ) else 0)*(if row j b y then (1:ℝ) else 0)

/-- Dropping the other sampled roots changes only the two exterior witness legs.
The two sampled roots themselves were already excluded from the exterior codegree. -/
theorem emptyRootBlock_exteriorCodegree_split (A : V→V→Bool) (row : I→Bool→V→Bool) (i : I)
    (x y : V) :
    exteriorCodegree (edgeWeight (multiRootGraph A row))
      (Sum.inl (i,false)) (Sum.inl (i,true)) (Sum.inr x) (Sum.inr y) =
        reducedCodegree A x y+droppedRootWitnesses row i x y := by
  unfold exteriorCodegree droppedRootWitnesses reducedCodegree
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro z _
    simp [edgeWeight,multiRootGraph]
    by_cases h : A y z = true
    · simp [h]
      rfl
    · simp [h]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j=i
    · subst j
      simp only [ite_true]
      apply Finset.sum_eq_zero
      intro b _
      cases b <;> simp
    · rw [ite_eq_right hj]
      apply Finset.sum_congr rfl
      intro b _
      simp [hj,edgeWeight,multiRootGraph]
      by_cases h : row j b y = true
      · simp [h]
        rfl
      · simp [h]

omit [Fintype V] [DecidableEq V] in
theorem droppedRootWitnesses_nonneg (row : I→Bool→V→Bool) (i : I) (x y : V) :
    0≤droppedRootWitnesses row i x y := by
  unfold droppedRootWitnesses
  apply Finset.sum_nonneg
  intro j _
  split
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _=>by positivity

end JSP960.BookPrivateCavity.SameM
