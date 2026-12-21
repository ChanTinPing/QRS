module

public import SATReversePairStartPrice
@[expose] public section

/-! Zero-distance clause comparison, with the same bit-corrected
normalization as the comparison kernel on subsequent levels. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory Topology
open Set MeasureTheory Filter InformationTheory ProbabilityTheory Response.ER
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def visiblePairBase (n : ℕ) : ℝ≥0∞ :=
  ∑' j : VariableLabel n,variableCavityRecordLaw (variableLabelCell n j) *
    ∑ b : Bool,∑' s,∑' t,
      rootPairToll n (variableFixedCavity n j) (interiorized variableFieldVal) s t b

theorem visiblePairBase_le (n : ℕ) :
    visiblePairBase n ≤ (40*4) *
      ∑' j,cellPay variableCavityRecordLaw (literalVariableLabel n) variableFieldInv variableFieldLive j := by
  unfold visiblePairBase
  rw [← ENNReal.tsum_mul_left]
  refine (_root_.tsum_le_tsum (α := ENNReal)) fun j=>?_
  by_cases h0 : variableCavityRecordLaw (variableLabelCell n j)=0
  · rw [h0,zero_mul]
    exact zero_le
  let ξ := variableFixedCavity n j
  let _ : IsProbabilityMeasure ξ := cond_isProbabilityMeasure h0
  let X := interiorized variableFieldVal
  have hx := interiorized_measurable variableFieldVal_measurable
  have hi : Integrable (fieldInverse ∘ X) ξ := by
    simpa only [pow_one,Function.comp_def,X,ξ,variableFixedCavity] using
      (reportCavity_integrable (r:=literalVariableLabel n) variableCavityRecordLaw (variableInterior_moment 1) j)
  have h8 : Integrable (fun a=>(fieldInverse (X a))^8) ξ :=
    reportCavity_integrable variableCavityRecordLaw (variableInterior_moment 8) j
  have hg : (∑ b : Bool,∑' s,∑' t,rootPairToll n ξ X s t b)≤reverseRefreshFactor ξ X*4 := by
    rw [Fintype.sum_bool]
    exact (add_le_add (rootPairToll_sum n ξ hx hi h8 true)
      (rootPairToll_sum n ξ hx hi h8 false)).trans_eq (by rw [← mul_add]; norm_num; rfl)
  refine (mul_le_mul' le_rfl hg).trans_eq ?_
  have hE := reverseRefreshFactor_cellPay variableCavityRecordLaw hx (variableInterior_moment 8)
    (literalVariableLabel n) j
  rw [← mul_assoc]
  exact (congrArg (fun z=>z*4) hE).trans (by
    change (40*cellPay variableCavityRecordLaw (literalVariableLabel n) variableFieldInv variableFieldLive j)*
      4=_
    ac_rfl)

theorem visiblePairBase_tendsto :
    Tendsto (fun n=>visiblePairBase n) atTop (𝓝 0) := by
  have hm := interiorized_measurable variableFieldVal_measurable
  have h := fixedForwardCells_vanish variableCavityRecordLaw
    (show Measurable variableFieldInv from fieldInverse_measurable.comp hm)
    (show Integrable variableFieldInv variableCavityRecordLaw from
      by simpa only [pow_one,variableFieldInv,Function.comp_def] using variableInterior_moment 1)
    (variableInterior_moment 18) (fun z=>fieldInverse_nonneg (interiorized variableFieldVal z))
    (show Measurable variableFieldLive from measurable_subtypeVal.comp hm)
    (fun z=>⟨(interiorized variableFieldVal z).property.1,(interiorized variableFieldVal z).property.2.le⟩)
    literalVariableLabel literalVariableLabel_measurable (fun n a=>(finiteShapeField n a.1).val)
    (fun n a=>(finiteShapeField n a.1).property) variableFieldLive_L1
  have hC : (40:ℝ≥0∞)*4≠∞ :=
    by norm_num
  have h' := ENNReal.Tendsto.const_mul (a:=40*4) h (Or.inr hC)
  simp only [mul_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _=>bot_le)
    (fun n=>visiblePairBase_le n)

#print axioms visiblePairBase_tendsto
end Response.SATModel.ReverseReport
