module

public import TrueFourCycleLongInjectiveOrderedRectangle
public import TrueFourCycleIndependentOffShortActualTauDepthArmPartition
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The same *literal* coefficient at the same dial, with the one
factor of 2 going from original orientation to both ordered arms.
The wide depth guard J stays unchanged in the short rectangle. -/
theorem longInjective_actual_orientation_rectangle_complement
    (N d k B L J : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (hL : L≤J) (dial : ℝ) :
    let f := degreeGateNativeMarkedCoefficient N d G 1 dial
    2*((∑ z∈offShortActualOneOrientedCell N d k B J J G base τ e hS,f z)-
       (∑ z∈offShortActualOneOrientedCell N d k B L J G base τ e hS,f z)) =
    ∑ a∈range (J+1),∑ b∈range (J+1),
      ∑ z∈longInjectiveOrderedCell N d k B L J a b G base τ e hS,f z := by
  classical
  intro f
  let P (a b : ℕ) := ∑ z∈offShortActualOrderedLengthCell N d k B L J a b G base τ e hS,f z
  let Q (a b : ℕ) := ∑ z∈longInjectiveOrderedCell N d k B L J a b G base τ e hS,f z
  have hP (a b : ℕ) (h : L<a∨L<b) : P a b=0 := by
    unfold P
    rw [longInjective_actual_ordered_short_empty N d k B L J a b G base τ e hS he h,
      sum_empty]
  have hSub : range (L+1)⊆range (J+1) := by
    intro x hx
    exact mem_range.mpr (by have := mem_range.mp hx; omega)
  have hRect : (∑ a∈range (L+1),∑ b∈range (L+1),P a b)=
      ∑ a∈range (J+1),∑ b∈range (J+1),P a b := by
    calc
      _ = ∑ a∈range (L+1),∑ b∈range (J+1),P a b := by
        apply sum_congr rfl
        intro a _
        exact sum_subset hSub (fun b _ hb=>hP a b (Or.inr (by
          simpa only [mem_range,not_lt] using! hb)))
      _ = _ := by
        refine sum_subset hSub (fun a _ ha=>?_ )
        exact sum_eq_zero (fun b _=>hP a b (Or.inl (by
          simpa only [mem_range,not_lt] using! ha)))
  have hFold : (∑ a∈range (J+1),∑ b∈range (J+1),
        ∑ z∈offShortActualOrderedLengthCell N d k B J J a b G base τ e hS,f z) =
      (∑ a∈range (J+1),∑ b∈range (J+1),P a b)+
        ∑ a∈range (J+1),∑ b∈range (J+1),Q a b := by
    rw [←Finset.sum_add_distrib]
    refine sum_congr rfl (fun a ha=>?_ )
    rw [←Finset.sum_add_distrib]
    exact sum_congr rfl (fun b hb=>longInjective_actual_ordered_rectangle_sum N d k B L J a b
      G base τ e hS he (Nat.le_of_lt_succ (mem_range.mp ha))
        (Nat.le_of_lt_succ (mem_range.mp hb)) f)
  rw [mul_sub,off_short_actual_tau_depth_arm_partition N d k B J J G base τ e hS he dial,
    off_short_actual_tau_depth_arm_partition N d k B L J G base τ e hS he dial]
  change _-(∑ a∈range (L+1),∑ b∈range (L+1),P a b)=∑ a∈range (J+1),∑ b∈range (J+1),Q a b
  rw [hFold,hRect]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
