module

public import TrueFourCycleEffectiveMarkMeasurable
public import TrueFourCycleEffectiveMarkedRectangleReal
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

abbrev EffectiveProbeTape (L : ℕ) := (Fin L→ℝ) × (EffectivePathLifeKey L→ℝ)

theorem effective_left_lifetime_event_measurable {L : ℕ} (k : ℕ) (t : ℝ)
    (i : EffectivePathLifeKey L) :
    MeasurableSet {z : EffectiveProbeTape L | z.2 i∈effectiveDeadlineSet (effectiveLeftDeadline z.1 k t i)} := by
  have hLife (j : EffectivePathLifeKey L) : Measurable (fun z : EffectiveProbeTape L=>z.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hMark (j : Fin L) : Measurable (fun z : EffectiveProbeTape L=>z.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  cases i with
  | inl i =>
    by_cases h0 : i.val=0
    · simp only [effectiveLeftDeadline,dite_eq_left h0,effectiveDeadlineSet,Set.mem_Ioi]
      exact measurableSet_lt measurable_const (hLife (.inl i))
    · by_cases hi : i.val≤k
      · simp only [effectiveLeftDeadline,dite_eq_right h0,ite_eq_left hi,effectiveDeadlineSet,Set.mem_Ioi]
        exact measurableSet_lt (hMark _) (hLife (.inl i))
      · simp [effectiveLeftDeadline,h0,hi,effectiveDeadlineSet]
  | inr i =>
    by_cases hi : i.val<k
    · simp only [effectiveLeftDeadline,ite_eq_left hi,effectiveDeadlineSet,Set.mem_Ioi]
      exact measurableSet_lt (hMark i) (hLife (.inr i))
    · simp [effectiveLeftDeadline,hi,effectiveDeadlineSet]

theorem effective_right_lifetime_event_measurable {L : ℕ} (k : ℕ) (t : ℝ)
    (i : EffectivePathLifeKey L) :
    MeasurableSet {z : EffectiveProbeTape L | z.2 i∈effectiveDeadlineSet (effectiveRightDeadline z.1 k t i)} := by
  let f (z : EffectiveProbeTape L) : EffectiveProbeTape L :=
    (fun j=>z.1 j.rev, fun j=>z.2 (effectivePathLifeRev j))
  have hf : Measurable f :=
    (Measurable.of_eval fun j=>(measurable_pi_apply j.rev).comp measurable_fst).prodMk
      (Measurable.of_eval fun j=>(measurable_pi_apply (effectivePathLifeRev j)).comp measurable_snd)
  have hZ := (effective_left_lifetime_event_measurable k t (effectivePathLifeRev i)).preimage hf
  simpa only [preimage_ofPred_eq,f,effectiveRightDeadline,effective_path_life_rev_rev] using hZ

def EffectiveJointProbeEvent {L : ℕ} (k l : ℕ) (t s : ℝ) : Set (EffectiveProbeTape L) :=
  {z | (EffectiveOrderedMarkPrefix z.1 k t ∧ EffectiveOrderedMarkPrefix (fun i=>z.1 i.rev) l s) ∧
      ∀ i,z.2 i∈effectiveDeadlineSet (effectiveLeftDeadline z.1 k t i) ∧
      z.2 i∈effectiveDeadlineSet (effectiveRightDeadline z.1 l s i)}

theorem effective_joint_probe_event_measurable {L : ℕ} (k l : ℕ) (t s : ℝ) :
    MeasurableSet (EffectiveJointProbeEvent (L:=L) k l t s) := by
  unfold EffectiveJointProbeEvent
  simp only [ofPred_and,ofPred_forall]
  refine ((effective_ordered_prefix_measurable k t).preimage measurable_fst).inter
    ((effective_ordered_reflected_prefix_measurable l s).preimage measurable_fst) |>.inter ?_
  exact MeasurableSet.iInter (fun i=>(effective_left_lifetime_event_measurable k t i).inter
    (effective_right_lifetime_event_measurable l s i))

/-- Actual paired accept-eligibility rectangle in the effective tape
is the integral of the defined joint mark kernel, no extra measurability
premise or identification of opposite raw clocks. -/
theorem effective_probe_joint_probability_integral {L : ℕ} (k l : ℕ) (t s : ℝ)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    (((Measure.pi μ).prod (Measure.pi ν)) (EffectiveJointProbeEvent k l t s)).toReal =
      ∫ x,effectiveJointMarkWeight ν k l t s x ∂Measure.pi μ := by
  classical
  unfold EffectiveJointProbeEvent effectiveJointMarkWeight
  convert effective_marked_lifetime_rectangle_real (Measure.pi μ) ν
    (fun m=>EffectiveOrderedMarkPrefix m k t ∧ EffectiveOrderedMarkPrefix (fun i=>m i.rev) l s)
    (fun m=>effectiveLeftDeadline m k t) (fun m=>effectiveRightDeadline m l s)
    (effective_joint_probe_event_measurable k l t s) using 1

#print axioms effective_probe_joint_probability_integral
end
end JSP960.TrueFourCycle
