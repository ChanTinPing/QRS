module

public import SATReverseSoftDebt
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}


open Response.ER Response.SATSign.Schur NorthRoundState

def weightedDebt (K : HalfReader d) (p : WholeHalf) :=
  bareRound.witness p * (bareRound.C p * actualDebt K p)

theorem debt_unit (K : HalfReader d) (p : WholeHalf) :
    weightedDebt K p ∈ Icc 0 1 := by
  refine bareRound.witness_times_request (G:=fun p=>bareRound.C p * actualDebt K p) ?_ p
  intro x
  exact ⟨mul_nonneg (bareRound.C_range x).1 (debt_range K x).1,
    mul_le_of_le_one_right (bareRound.C_range x).1 (debt_range K x).2⟩

theorem debt_measurable (K : HalfReader d) : Measurable (weightedDebt K) :=
  bareRound.measWitness.mul (bareRound.measC.mul (debt_meas K))

theorem paidV_eq (K : HalfReader d) :
    paidV variableTest K = ENNReal.ofReal (∫ p,weightedDebt K p ∂wholeBareLaw) := by
  have hm : Measurable (fun z : VariableRecord =>
      ENNReal.ofReal (variableTest (variableFieldLive z)) *
        miss (vSignal z) (variablePay K z)) :=
    ((variableTest_meas.comp vMeasure).ennreal_ofReal).mul (miss_meas vSignal_meas (variablePay_meas K))
  rw [paidV,variableCavityRecordLaw,Measure.lintegral_compProd hm,
    ofReal_integral_eq_lintegral_ofReal
      (integrable_unit_variable _ (debt_measurable K) (debt_unit K))
      (.of_forall fun x=>(debt_unit K x).1)]
  apply lintegral_congr_ae
  filter_upwards [bareValid_ae,halfFullKernel_owns_bare,halfFullKernel_local,
    softRoot_ae_halfSoft,actualConditionalSoft_mass (0 : Fin 3)] with p hp hb hl hs hc
  have he : halfFullKernel p {r|softRoot r} = ENNReal.ofReal (bareRound.C p) := by
    rw [measure_congr hs,hc,NorthRoundState.C,(bareRound_actual p hp).1,(bareRound_actual p hp).2.1]
    rfl
  have hmeas : Measurable (fun r=>miss (vSignal (p,r)) (variablePay K (p,r))) :=
    (miss_meas vSignal_meas (variablePay_meas K)).comp measurable_prodMk_left
  have hv : (∫⁻ r,miss (vSignal (p,r)) (variablePay K (p,r)) ∂halfFullKernel p) =
      ENNReal.ofReal (actualDebt K p) * halfFullKernel p {r | softRoot r} := by
    rw [← setLIntegral_const,← lintegral_indicator softRoot_measurable]
    apply lintegral_congr_ae
    filter_upwards [hb,hl] with r hr h
    rw [←hr]
    exact pay_soft_root K r h
  have hn : 0 ≤ bareRound.witness p :=
    zero_le_one.trans (northWitnessEval_range (bareRound.U_range p)).1
  simp only [vRaw p _ hp]
  rw [lintegral_const_mul _ hmeas,hv,he,weightedDebt,ENNReal.ofReal_mul hn,
    ENNReal.ofReal_mul (bareRound.C_range p).1,mul_comm (ENNReal.ofReal (actualDebt K p))]
  rfl

#print axioms paidV_eq
end Response.SATModel.ReverseReport
