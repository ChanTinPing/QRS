module

public import SATReverseActualVariableSeries
public import SATReverseActualSocketKLLimit
@[expose] public section

/-! A limit on the whole forward record. Take the real forward
clause cells, all reverse variable shapes, both bits, and the
whole sum over even and odd distances. Neither its hidden-depth
schedule nor the number of terms in a truncation costs anything. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory Topology
open Set MeasureTheory Filter InformationTheory ProbabilityTheory Response.ER
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {A J : Type*} [MeasurableSpace A]

theorem reverseRefreshFactor_cellPay (μ : Measure A) [IsProbabilityMeasure μ]
    {x : A→InteriorField} (hx : Measurable x)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) μ)
    (r : A→J) (j : J) :
    μ (r ⁻¹' {j}) * reverseRefreshFactor (reportCavity μ r j) x =
    40 * cellPay μ r (fieldInverse ∘ x) (fun z=>(x z).val) j := by
  by_cases h0 : μ (r ⁻¹' {j})=0
  · simp [cellPay,h0]
  let ξ := reportCavity μ r j
  let _ : IsProbabilityMeasure ξ := cond_isProbabilityMeasure h0
  let iv := fieldInverse ∘ x
  let f := fun z=>(x z).val
  have hm : Measurable iv := fieldInverse_measurable.comp hx
  have hf : Measurable f := measurable_subtypeVal.comp hx
  have hI : Integrable (fun a=>(iv a)^8) ξ := reportCavity_integrable μ h8 j
  have hP := cavityPairCharge_ofReal ξ hm hf (fun z=>fieldInverse_nonneg _) hI
    (fun z=>⟨(x z).property.1,(x z).property.2.le⟩)
  have hN : 0≤∫ z,iv z ∂ξ := integral_nonneg fun z=>fieldInverse_nonneg _
  let H := ∫ z,iv z ∂ξ
  let W := ∫ p,cavityPairCharge iv f p ∂ξ.prod ξ
  let E := ∫⁻ p,ENNReal.ofReal (cavityPairCharge iv f p) ∂ξ.prod ξ
  let β := μ (r ⁻¹' {j})
  change β*ENNReal.ofReal (40*H*W)=40*(β*ENNReal.ofReal H*E)
  rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ)≤40) hN),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤40),show ENNReal.ofReal W=E from hP]
  norm_num
  ac_rfl

def visibleVariableBill (n : ℕ) (k l : ℕ→ℕ) : ℝ≥0∞ :=
  ∑' j : ClauseLabel n,clauseCavityRecordLaw (clauseLabelCell n j) *
    variableReverseSeries (clauseFixedCavity n j) (interiorized clauseFieldVal) k l

theorem visibleVariableBill_le (n : ℕ) (k l : ℕ→ℕ) :
    visibleVariableBill n k l ≤ (40*(2*variableReverseTotal)) *
      ∑' j,cellPay clauseCavityRecordLaw (literalClauseLabel n) clauseFieldInv clauseFieldLive j := by
  unfold visibleVariableBill
  rw [← ENNReal.tsum_mul_left]
  refine (_root_.tsum_le_tsum (α := ENNReal)) fun j=>?_
  by_cases h0 : clauseCavityRecordLaw (clauseLabelCell n j)=0
  · rw [h0,zero_mul]
    exact zero_le
  let ξ := clauseFixedCavity n j
  let _ : IsProbabilityMeasure ξ := cond_isProbabilityMeasure h0
  let X := interiorized clauseFieldVal
  have hx := interiorized_measurable clauseFieldVal_measurable
  have hi : Integrable (fieldInverse ∘ X) ξ := by
    simpa only [pow_one,Function.comp_def,X,ξ,clauseFixedCavity] using
      (reportCavity_integrable (r:=literalClauseLabel n) clauseCavityRecordLaw (clauseInterior_moment 1) j)
  have h8 : Integrable (fun a=>(fieldInverse (X a))^8) ξ :=
    reportCavity_integrable clauseCavityRecordLaw (clauseInterior_moment 8) j
  refine (mul_le_mul' le_rfl (variableReverseSeries_bound ξ hx hi h8 k l)).trans_eq ?_
  have hE := reverseRefreshFactor_cellPay clauseCavityRecordLaw hx (clauseInterior_moment 8)
    (literalClauseLabel n) j
  rw [← mul_assoc]
  exact (congrArg (fun z=>z*(2*variableReverseTotal)) hE).trans (by
    change (40*cellPay clauseCavityRecordLaw (literalClauseLabel n) clauseFieldInv clauseFieldLive j)*
      (2*variableReverseTotal)=_
    ac_rfl)

theorem visibleVariableBill_tendsto (k l : ℕ→ℕ→ℕ) :
    Tendsto (fun n=>visibleVariableBill n (k n) (l n)) atTop (𝓝 0) := by
  have hm := interiorized_measurable clauseFieldVal_measurable
  have h := fixedForwardCells_vanish clauseCavityRecordLaw
    (show Measurable clauseFieldInv from fieldInverse_measurable.comp hm)
    (show Integrable clauseFieldInv clauseCavityRecordLaw from
      by simpa only [pow_one,clauseFieldInv,Function.comp_def] using clauseInterior_moment 1)
    (clauseInterior_moment 18) (fun z=>fieldInverse_nonneg (interiorized clauseFieldVal z))
    (show Measurable clauseFieldLive from measurable_subtypeVal.comp hm)
    (fun z=>⟨(interiorized clauseFieldVal z).property.1,(interiorized clauseFieldVal z).property.2.le⟩)
    literalClauseLabel literalClauseLabel_measurable clauseShapeEstimator clauseShapeEstimator_range clauseFieldLive_L1
  have hC : 40*(2*variableReverseTotal)≠∞ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by norm_num) variableReverseTotal_finite)
  have h' := ENNReal.Tendsto.const_mul (a:=40*(2*variableReverseTotal)) h (Or.inr hC)
  simp only [mul_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _=>bot_le)
    (fun n=>visibleVariableBill_le n (k n) (l n))

#print axioms reverseRefreshFactor_cellPay
#print axioms visibleVariableBill_le
#print axioms visibleVariableBill_tendsto
end Response.SATModel.ReverseReport
