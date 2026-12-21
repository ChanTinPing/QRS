module

-- Source-only: collapse disjoint endpoint fibres before pricing a positive arrival.
public import TrueFourCycleAdjacentOpenFixedEndpointWord
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section

/-- The later endpoint is not a second independent index: it is the
last physical label in the same word. This ensures that the fixed
initial row pays one repeat/true-chord charge, not |N_v| copies.
A final-neighbour restriction is kept as the literal terminal tag. -/
theorem adjacent_physical_free_arrival_sum {L : ℕ} (g : Graph) (v : GraphVertex g)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (u : effectivePhysicalSpoke g v)
    (A : effectivePhysicalSpoke g v→Prop)
    (F : (Fin (L+1)→effectivePhysicalSpoke g v)→ℝ) :
    (∑ w : effectivePhysicalSpoke g v,if A w then
      (∑ x : AdjacentEndpointFunctions g v L (offEndpoint v.val u.val.val) (offEndpoint v.val w.val.val),
        F x.val) else 0) =
    ∑ W : Fin L→effectivePhysicalSpoke g v,
      if A (effectiveWalkTarget u W) then F (Fin.cons u W) else 0 := by
  classical
  let R (W : Fin L→effectivePhysicalSpoke g v) := F (Fin.cons u W)
  have hEach (w : effectivePhysicalSpoke g v) :
      (if A w then
        (∑ x : AdjacentEndpointFunctions g v L (offEndpoint v.val u.val.val) (offEndpoint v.val w.val.val),
          F x.val) else 0) =
      ∑ W : Fin L→effectivePhysicalSpoke g v,
        if A w ∧ effectiveWalkTarget u W=w then R W else 0 := by
    by_cases h : A w
    · simp only [if_pos h,h,true_and,R]
      exact adjacent_physical_fixed_word_sum g v hSort u w F
    · simp only [if_neg h,h,false_and,if_false,sum_const_zero]
  simp_rw [hEach]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro W _
  let z := effectiveWalkTarget u W
  change (∑ w : effectivePhysicalSpoke g v,if A w ∧ z=w then R W else 0)=if A z then R W else 0
  rw [Finset.sum_eq_single z]
  · simp
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

#print axioms adjacent_physical_free_arrival_sum
end
end JSP960.TrueFourCycle
