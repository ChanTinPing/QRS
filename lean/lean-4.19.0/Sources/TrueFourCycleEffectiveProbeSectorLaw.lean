module

public import TrueFourCycleEffectiveProbeMarginals
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem effective_probe_many_shared_marks_probability_zero {L k l : ℕ}
    (hk : k≤L) (hl : l≤L) (h : L+2≤k+l) (t s : ℝ)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    (((Measure.pi μ).prod (Measure.pi ν)) (EffectiveJointProbeEvent k l t s)).toReal=0 := by
  rw [effective_probe_joint_probability_integral]
  simp_rw [effective_many_shared_marks_joint_weight_zero hk hl h _ t s ν]
  exact integral_zero _ _

theorem effective_probe_shared_one_factor_probability {L k l : ℕ}
    (hk : k≤L) (hl : l≤L) (h : k+l=L+1) (t s : ℝ)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    let j : Fin L := ⟨k-1,by omega⟩
    (((Measure.pi μ).prod (Measure.pi ν)) (EffectiveJointProbeEvent k l t s)).toReal =
      ∫ marks, if EffectiveOrderedMarkPrefix marks k t ∧
          EffectiveOrderedMarkPrefix (fun i=>marks i.rev) l s
        then offLifetimeTail (ν (.inr j)) (marks j) *
          ∏ i∈univ.erase (.inr j),effectiveDeadlineTail (ν i)
            (effectiveSharedFactorRest j (effectiveLeftDeadline marks k t)
              (effectiveRightDeadline marks l s) i)
        else 0 ∂Measure.pi μ := by
  dsimp only
  rw [effective_probe_joint_probability_integral]
  apply integral_congr_ae
  filter_upwards [] with marks
  exact effective_shared_mark_joint_weight_exact hk hl h marks t s ν

#print axioms effective_probe_many_shared_marks_probability_zero
#print axioms effective_probe_shared_one_factor_probability
end
end JSP960.TrueFourCycle
