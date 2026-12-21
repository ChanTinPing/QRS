module

public import TrueFourCycleEffectiveMarkedKernel
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def effectiveVertexMeetingMarkKernel {L k l : ℕ} (h : k+l=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ) (marks : Fin L→ℝ) : ℝ :=
  let j : EffectivePathLifeKey L := .inl ⟨k,by omega⟩
  let a := effectiveLeftDeadline marks k t
  let b := effectiveRightDeadline marks l s
  if EffectiveOrderedMarkPrefix marks k t ∧ EffectiveOrderedMarkPrefix (fun i=>marks i.rev) l s
  then (effectiveDeadlineTail (ν j) (effectiveDeadlineMerge (a j) (b j)) -
          effectiveDeadlineTail (ν j) (a j)*effectiveDeadlineTail (ν j) (b j)) *
        ∏ i∈univ.erase j,effectiveDeadlineTail (ν i) (effectiveDeadlineMerge (a i) (b i))
  else 0

theorem effective_integrated_vertex_mark_covariance {L k l : ℕ} (h : k+l=L)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s : ℝ)
    (hJ : Integrable (effectiveJointMarkWeight ν k l t s) (Measure.pi μ))
    (hAB : Integrable (fun x=>effectiveLeftMarkWeight ν k t x*effectiveRightMarkWeight ν l s x)
      (Measure.pi μ)) :
    (∫ x, effectiveJointMarkWeight ν k l t s x ∂Measure.pi μ) -
      (∫ x, effectiveLeftMarkWeight ν k t x ∂Measure.pi μ) *
        (∫ x, effectiveRightMarkWeight ν l s x ∂Measure.pi μ) =
      ∫ x, effectiveVertexMeetingMarkKernel h ν t s x ∂Measure.pi μ := by
  rw [←effective_shared_vertex_independent_mark_comparator h μ ν t s,←integral_sub hJ hAB]
  apply integral_congr_ae
  filter_upwards [] with x
  exact effective_vertex_joint_minus_product_mark_weight h x t s ν

#print axioms effective_integrated_vertex_mark_covariance
end
end JSP960.TrueFourCycle
