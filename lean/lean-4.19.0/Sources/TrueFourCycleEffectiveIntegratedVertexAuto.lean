module

public import TrueFourCycleEffectiveIntegratedVertex
public import TrueFourCycleEffectiveMarkIntegrable
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

theorem effective_tail_product_bounds {I : Type*} [Fintype I]
    (ν : I→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (d : I→Option ℝ) :
    0≤(∏ i,effectiveDeadlineTail (ν i) (d i)) ∧ (∏ i,effectiveDeadlineTail (ν i) (d i))≤1 := by
  exact ⟨prod_nonneg (fun i _=>(effective_deadline_tail_bounds (ν i) (d i)).1),
    prod_le_one₀ (fun i _=>(effective_deadline_tail_bounds (ν i) (d i)).1)
      (fun i _=>(effective_deadline_tail_bounds (ν i) (d i)).2)⟩

theorem effective_left_mark_weight_bounds {L : ℕ} (ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (k : ℕ) (t : ℝ) (x : Fin L→ℝ) :
    0≤effectiveLeftMarkWeight ν k t x ∧ effectiveLeftMarkWeight ν k t x≤1 := by
  unfold effectiveLeftMarkWeight
  split
  · exact effective_tail_product_bounds ν _
  · norm_num

theorem effective_right_mark_weight_bounds {L : ℕ} (ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (k : ℕ) (t : ℝ) (x : Fin L→ℝ) :
    0≤effectiveRightMarkWeight ν k t x ∧ effectiveRightMarkWeight ν k t x≤1 := by
  unfold effectiveRightMarkWeight
  split
  · exact effective_tail_product_bounds ν _
  · norm_num

theorem effective_joint_mark_weight_bounds {L : ℕ} (ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (k l : ℕ) (t s : ℝ) (x : Fin L→ℝ) :
    0≤effectiveJointMarkWeight ν k l t s x ∧ effectiveJointMarkWeight ν k l t s x≤1 := by
  unfold effectiveJointMarkWeight
  split
  · exact effective_tail_product_bounds ν _
  · norm_num

/-- In the true finite independent product clocks, no extra regularity
or integrability assumption is needed at the isolated shared-spoke. -/
theorem effective_integrated_vertex_mark_covariance_auto {L k l : ℕ} (h : k+l=L)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s : ℝ) :
    (∫ x, effectiveJointMarkWeight ν k l t s x ∂Measure.pi μ) -
      (∫ x, effectiveLeftMarkWeight ν k t x ∂Measure.pi μ) *
        (∫ x, effectiveRightMarkWeight ν l s x ∂Measure.pi μ) =
      ∫ x, effectiveVertexMeetingMarkKernel h ν t s x ∂Measure.pi μ := by
  refine effective_integrated_vertex_mark_covariance h μ ν t s ?_ ?_
  · apply (integrable_const (μ:=Measure.pi μ) (1:ℝ)).mono'
      (effective_joint_mark_weight_measurable ν k l t s).aestronglyMeasurable
    filter_upwards [] with x
    have H := effective_joint_mark_weight_bounds ν k l t s x
    simpa [Real.norm_eq_abs,abs_of_nonneg H.1] using H.2
  · apply (integrable_const (μ:=Measure.pi μ) (1:ℝ)).mono'
      ((effective_left_mark_weight_measurable ν k t).mul
        (effective_right_mark_weight_measurable ν l s)).aestronglyMeasurable
    filter_upwards [] with x
    have hL := effective_left_mark_weight_bounds ν k t x
    have hR := effective_right_mark_weight_bounds ν l s x
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_of_nonneg (mul_nonneg hL.1 hR.1)]
    exact ((mul_le_of_le_one_left hR.1 hL.2).trans hR.2)

#print axioms effective_integrated_vertex_mark_covariance_auto
end
end JSP960.TrueFourCycle
