module

public import TrueFourCycleEffectiveProbeEvent
public import TrueFourCycleEffectiveIntegratedVertexAuto
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

def EffectiveLeftProbeEvent {L : ℕ} (k : ℕ) (t : ℝ) : Set (EffectiveProbeTape L) :=
  {z | EffectiveOrderedMarkPrefix z.1 k t ∧
      ∀ i,z.2 i∈effectiveDeadlineSet (effectiveLeftDeadline z.1 k t i)}

def EffectiveRightProbeEvent {L : ℕ} (k : ℕ) (t : ℝ) : Set (EffectiveProbeTape L) :=
  {z | EffectiveOrderedMarkPrefix (fun i=>z.1 i.rev) k t ∧
      ∀ i,z.2 i∈effectiveDeadlineSet (effectiveRightDeadline z.1 k t i)}

theorem effective_left_probe_event_measurable {L : ℕ} (k : ℕ) (t : ℝ) :
    MeasurableSet (EffectiveLeftProbeEvent (L:=L) k t) := by
  unfold EffectiveLeftProbeEvent
  simp only [ofPred_and,ofPred_forall]
  exact ((effective_ordered_prefix_measurable k t).preimage measurable_fst).inter
    (MeasurableSet.iInter (fun i=>effective_left_lifetime_event_measurable k t i))

theorem effective_right_probe_event_measurable {L : ℕ} (k : ℕ) (t : ℝ) :
    MeasurableSet (EffectiveRightProbeEvent (L:=L) k t) := by
  unfold EffectiveRightProbeEvent
  simp only [ofPred_and,ofPred_forall]
  exact ((effective_ordered_reflected_prefix_measurable k t).preimage measurable_fst).inter
    (MeasurableSet.iInter (fun i=>effective_right_lifetime_event_measurable k t i))

theorem effective_deadline_merge_right_none (opt : Option ℝ) :
    effectiveDeadlineMerge opt none=opt := by cases opt <;> rfl

theorem effective_probe_left_probability_integral {L : ℕ} (k : ℕ) (t : ℝ)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    (((Measure.pi μ).prod (Measure.pi ν)) (EffectiveLeftProbeEvent k t)).toReal =
      ∫ x,effectiveLeftMarkWeight ν k t x ∂Measure.pi μ := by
  classical
  unfold EffectiveLeftProbeEvent effectiveLeftMarkWeight
  have hEv := effective_left_probe_event_measurable (L:=L) k t
  unfold EffectiveLeftProbeEvent at hEv
  have H := effective_marked_lifetime_rectangle_real (Measure.pi μ) ν
    (fun m=>EffectiveOrderedMarkPrefix m k t)
    (fun m=>effectiveLeftDeadline m k t) (fun _ _=>none)
    (by simpa only [effectiveDeadlineSet,mem_univ,and_true] using hEv)
  simpa only [effectiveDeadlineSet,mem_univ,and_true,effective_deadline_merge_right_none] using H

theorem effective_probe_right_probability_integral {L : ℕ} (k : ℕ) (t : ℝ)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    (((Measure.pi μ).prod (Measure.pi ν)) (EffectiveRightProbeEvent k t)).toReal =
      ∫ x,effectiveRightMarkWeight ν k t x ∂Measure.pi μ := by
  classical
  unfold EffectiveRightProbeEvent effectiveRightMarkWeight
  have hEv := effective_right_probe_event_measurable (L:=L) k t
  unfold EffectiveRightProbeEvent at hEv
  have H := effective_marked_lifetime_rectangle_real (Measure.pi μ) ν
    (fun m=>EffectiveOrderedMarkPrefix (fun i=>m i.rev) k t)
    (fun _ _=>none) (fun m=>effectiveRightDeadline m k t)
    (by simpa only [effectiveDeadlineSet,mem_univ,true_and] using hEv)
  simpa only [effectiveDeadlineSet,mem_univ,true_and,effectiveDeadlineMerge] using H

/-- Exact effective endpoint-probe covariance on the one-spoke sector, as
probabilities of literal tape events. The marginal product does not
need another effective-average approximation. -/
theorem effective_probe_one_spoke_covariance {L k l : ℕ} (h : k+l=L) (t s : ℝ)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    let P := (Measure.pi μ).prod (Measure.pi ν)
    (P (EffectiveJointProbeEvent k l t s)).toReal -
      (P (EffectiveLeftProbeEvent k t)).toReal * (P (EffectiveRightProbeEvent l s)).toReal =
      ∫ x,effectiveVertexMeetingMarkKernel h ν t s x ∂Measure.pi μ := by
  dsimp only
  rw [effective_probe_joint_probability_integral,effective_probe_left_probability_integral,
    effective_probe_right_probability_integral]
  exact effective_integrated_vertex_mark_covariance_auto h μ ν t s

#print axioms effective_probe_one_spoke_covariance
end
end JSP960.TrueFourCycle
