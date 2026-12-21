module

public import SATReverseActualSiblingSeries
public import SATReverseActualVariableLimit
@[expose] public section

/-! The clause root has two arms and keeps the other arm's bare shape
in the comparison. A zero-distance clause mask may discard the entire
reverse input at the original socket KL price. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory Topology
open Set MeasureTheory Filter InformationTheory ProbabilityTheory Response.ER
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {A : Type*} [MeasurableSpace A]

def averagedClauseArmSeries (ξ : Measure A) (x : A→InteriorField) (n : ℕ)
    (k l : ℕ→ℕ) : ℝ≥0∞ :=
  ∑' s : BareShape n,actualShapeMass n s *
    sibling_variableReverseSeries ξ x
      (reportCavity (bareWindowLaw n).toMeasure (readBareShape n) s) (cutRead n) k l

theorem averagedClauseArmSeries_bound (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ)
    (n : ℕ) (k l : ℕ→ℕ) :
    averagedClauseArmSeries ξ x n k l ≤ reverseRefreshFactor ξ x * (2*variableReverseTotal) := by
  have hM : (∑' s : BareShape n,actualShapeMass n s)=1 :=
    reportCell_mass_sum (bareWindowLaw n).toMeasure (readBareShape_measurable n)
  unfold averagedClauseArmSeries
  rw [← one_mul (reverseRefreshFactor ξ x * _),← hM,← ENNReal.tsum_mul_right]
  refine (_root_.tsum_le_tsum (α := ENNReal)) fun s=>?_
  by_cases hs : actualShapeMass n s=0
  · rw [hs,zero_mul]
    exact zero_le
  let θ := reportCavity (bareWindowLaw n).toMeasure (readBareShape n) s
  let _ : IsProbabilityMeasure θ := cond_isProbabilityMeasure hs
  have hz : Measurable (cutRead n) := measurable_subtypeVal.comp (windowField_meas n)
  exact mul_le_mul' le_rfl (sibling_variableReverseSeries_bound ξ hx hH h8 θ hz
    (fun u=>(windowField n u).property) k l)

def visibleClauseArmBill (n : ℕ) (k l : ℕ→ℕ) : ℝ≥0∞ :=
  ∑' j : VariableLabel n,variableCavityRecordLaw (variableLabelCell n j) *
    averagedClauseArmSeries (variableFixedCavity n j) (interiorized variableFieldVal) n k l

theorem visibleClauseArmBill_le (n : ℕ) (k l : ℕ→ℕ) :
    visibleClauseArmBill n k l ≤ (40*(2*variableReverseTotal)) *
      ∑' j,cellPay variableCavityRecordLaw (literalVariableLabel n) variableFieldInv variableFieldLive j := by
  unfold visibleClauseArmBill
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
  refine (mul_le_mul' le_rfl (averagedClauseArmSeries_bound ξ hx hi h8 n k l)).trans_eq ?_
  have hE := reverseRefreshFactor_cellPay variableCavityRecordLaw hx (variableInterior_moment 8)
    (literalVariableLabel n) j
  rw [← mul_assoc]
  exact (congrArg (fun z=>z*(2*variableReverseTotal)) hE).trans (by
    change (40*cellPay variableCavityRecordLaw (literalVariableLabel n) variableFieldInv variableFieldLive j)*
      (2*variableReverseTotal)=_
    ac_rfl)

theorem visibleClauseArmBill_tendsto (k l : ℕ→ℕ→ℕ) :
    Tendsto (fun n=>visibleClauseArmBill n (k n) (l n)) atTop (𝓝 0) := by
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
  have hC : 40*(2*variableReverseTotal)≠∞ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by norm_num) variableReverseTotal_finite)
  have h' := ENNReal.Tendsto.const_mul (a:=40*(2*variableReverseTotal)) h (Or.inr hC)
  simp only [mul_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _=>bot_le)
    (fun n=>visibleClauseArmBill_le n (k n) (l n))

def visibleClauseBill (n : ℕ) (k l : ℕ→ℕ) : ℝ≥0∞ :=
  actualVariableSocketKL n + 2*visibleClauseArmBill n k l

theorem visibleClauseBill_tendsto (k l : ℕ→ℕ→ℕ) :
    Tendsto (fun n=>visibleClauseBill n (k n) (l n)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (a:=2) (visibleClauseArmBill_tendsto k l) (Or.inr (by norm_num))
  simpa only [visibleClauseBill,mul_zero,add_zero] using actualVariableSocketKL_tendsto.add h

#print axioms averagedClauseArmSeries_bound
#print axioms visibleClauseArmBill_tendsto
#print axioms visibleClauseBill_tendsto
end Response.SATModel.ReverseReport
