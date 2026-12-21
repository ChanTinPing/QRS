module

public import SATReverseActualSocketKLAverage
@[expose] public section

/-! Both variable and clause sides of the genuine socket have
vanishing mean full-record KL to the original cavity continuation
as native label depth grows. This is a local input, before any
claim about an entire search window or selecting a report. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory Topology
open MeasureTheory Set Filter InformationTheory ProbabilityTheory Response.ER
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem variableFieldLive_L1 :
    Tendsto (fun n=>∫ p,|variableFieldLive p -
      (finiteShapeField n (literalVariableLabel n p).1).val| ∂variableCavityRecordLaw) atTop (𝓝 0) := by
  have h₀ (n : ℕ) : (∫ p,|variableFieldLive p-(finiteShapeField n (literalVariableLabel n p).1).val|
      ∂variableCavityRecordLaw) =
      ∫ p,|(wholeShapeField n p).val-(p 0).val| ∂wholeBareLaw := by
    let g := fun p : WholeHalf=>|(wholeShapeField n p).val-(p 0).val|
    have hM : Measurable g :=
      continuous_abs.measurable.comp ((measurable_subtypeVal.comp (wholeShapeField_measurable n)).sub
        halfField_measurable)
    have hF : Measure.map Prod.fst variableCavityRecordLaw=wholeBareLaw :=
      Measure.fst_compProd wholeBareLaw halfFullKernel
    rw [← hF,integral_map measurable_fst.aemeasurable hM.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [variableFieldVal_interior] with p hp
    unfold variableFieldLive
    rw [interiorized_eq hp,abs_sub_comm]
    rfl
  simp_rw [h₀]
  exact true_whole_shapeField_tendsto

theorem clauseFieldLive_L1 :
    Tendsto (fun n=>∫ p,|clauseFieldLive p -
      clauseShapeEstimator n (literalClauseLabel n p)| ∂clauseCavityRecordLaw) atTop (𝓝 0) := by
  have h₀ (n : ℕ) : (∫ p,|clauseFieldLive p-clauseShapeEstimator n (literalClauseLabel n p)|
      ∂clauseCavityRecordLaw) =
      ∫ p,|clauseFieldVal p-clauseShapeEstimator n (literalClauseLabel n p)| ∂clauseCavityRecordLaw := by
    apply integral_congr_ae
    filter_upwards [clauseFieldVal_interior] with p hp
    unfold clauseFieldLive
    rw [interiorized_eq hp]
  simp_rw [h₀]
  exact clauseShapeEstimator_tendsto

theorem actualVariableSocketKL_tendsto :
    Tendsto actualVariableSocketKL atTop (𝓝 0) := by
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
  have h' := ENNReal.Tendsto.const_mul (a:=4) h (Or.inr (by norm_num))
  simp only [mul_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _=>bot_le)
    actualVariableSocketKL_le

theorem actualClauseSocketKL_tendsto :
    Tendsto actualClauseSocketKL atTop (𝓝 0) := by
  have hm := interiorized_measurable clauseFieldVal_measurable
  have h := fixedForwardCells_vanish clauseCavityRecordLaw
    (show Measurable clauseFieldInv from fieldInverse_measurable.comp hm)
    (show Integrable clauseFieldInv clauseCavityRecordLaw from
      by simpa only [pow_one,clauseFieldInv,Function.comp_def] using clauseInterior_moment 1)
    (clauseInterior_moment 18) (fun z=>fieldInverse_nonneg (interiorized clauseFieldVal z))
    (show Measurable clauseFieldLive from measurable_subtypeVal.comp hm)
    (fun z=>⟨(interiorized clauseFieldVal z).property.1,(interiorized clauseFieldVal z).property.2.le⟩)
    literalClauseLabel literalClauseLabel_measurable clauseShapeEstimator clauseShapeEstimator_range clauseFieldLive_L1
  have h' := ENNReal.Tendsto.const_mul (a:=4) h (Or.inr (by norm_num))
  simp only [mul_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _=>bot_le)
    actualClauseSocketKL_le

#print axioms actualVariableSocketKL_tendsto
#print axioms actualClauseSocketKL_tendsto
end Response.SATModel.ReverseReport

