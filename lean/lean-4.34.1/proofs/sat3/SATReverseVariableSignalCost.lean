module

public import SATReverseForwardResidual
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}

theorem miss_integral {A : Type*} [MeasurableSpace A] (μ : Measure A)
    {b : A → Bool} (hb : Measurable b) (q : ℝ≥0∞) :
    (∫⁻ x,miss (b x) q ∂μ) = μ (b ⁻¹' {false}) * q := by
  have he : (fun x=>miss (b x) q) = (b ⁻¹' {false}).indicator (fun _=>q) := by
    funext x
    cases h : b x <;> simp [miss,indicator,h]
  rw [he,lintegral_indicator ((measurableSet_singleton _).preimage hb),setLIntegral_const,mul_comm]

theorem vMeasure : Measurable variableFieldLive :=
  measurable_subtypeVal.comp (interiorized_measurable variableFieldVal_measurable)
theorem cMeasure : Measurable clauseFieldLive :=
  measurable_subtypeVal.comp (interiorized_measurable clauseFieldVal_measurable)

theorem vRaw (p : WholeHalf) (r : MarkedPath) (hp : bareValid p) :
    variableFieldLive (p,r) = bareRound.U p := by
  have hx : variableFieldVal (p,r) = bareRound.U p := (bareRound_actual p hp).2.2.symm
  have hi : variableFieldVal (p,r) ∈ Ico 0 1 := hx.symm ▸ bareRound.U_range p
  rw [variableFieldLive,interiorized_eq hi]
  exact hx

theorem vMiss (K : HalfReader d) (p : WholeHalf) (hp : bareValid p)
    (hm : halfFullKernel p (rootWarning ⁻¹' {true})=ENNReal.ofReal (p 0).val) :
    (∫⁻ r,forwardV K (literalVariableLabel d (p,r)) ∂halfFullKernel p) =
      ENNReal.ofReal (1-bareRound.U p) * ENNReal.ofReal (realVariableGap K p) := by
  rw [(bareRound_actual p hp).2.2]
  exact (miss_integral (halfFullKernel p) rootWarning_measurable
    (ENNReal.ofReal (realVariableGap K p))).trans
      (congrArg (· * ENNReal.ofReal (realVariableGap K p)) (rawHalf_given_bit p hm false))

theorem scaledV_eq (K : HalfReader d) :
    scaledV variableTest K =
      ENNReal.ofReal (variablePayment bareRound wholeBareLaw (realVariableGap K)) := by
  have hm : Measurable (fun x : VariableRecord=>ENNReal.ofReal (variableTest (variableFieldLive x)) *
      forwardV K (literalVariableLabel d x)) :=
    ((variableTest_meas.comp vMeasure).ennreal_ofReal).mul
      ((measurable_of_countable (forwardV K)).comp (literalVariableLabel_measurable d))
  have hu : ∀ x,realVariableGap K x ∈ Icc 0 1 := fun _=>gap_range _
  rw [scaledV,variableCavityRecordLaw,Measure.lintegral_compProd hm,variablePayment,
    ofReal_integral_eq_lintegral_ofReal
      (paid_variable_integrable bareRound wholeBareLaw _ (measure_gapV K) hu)
      (.of_forall fun p=>(paid_variable_unit bareRound _ hu p).1)]
  apply lintegral_congr_ae
  filter_upwards [bareValid_ae,halfFullKernel_root_mass] with p hp hr
  have h₀ : Measurable (fun r=>forwardV K (literalVariableLabel d (p,r))) :=
    (measurable_of_countable (forwardV K)).comp
      ((literalVariableLabel_measurable d).comp measurable_prodMk_left)
  have hw : 0 ≤ variableTest (bareRound.U p) :=
    zero_le_one.trans (northWitnessEval_range (bareRound.U_range p)).1
  have hx : 0 ≤ 1-bareRound.U p := sub_nonneg.mpr (bareRound.U_range p).2.le
  simp only [vRaw p _ hp]
  rw [lintegral_const_mul _ h₀,vMiss K p hp hr,←mul_assoc,
    ← ENNReal.ofReal_mul hw,← ENNReal.ofReal_mul (mul_nonneg hw hx)]
  rfl

#print axioms scaledV_eq
end Response.SATModel.ReverseReport
