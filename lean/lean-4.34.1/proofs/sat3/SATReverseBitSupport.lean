module

public import SATReverseActualCommonZero
public import SATReverseStarLoop
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}

def vSignal (x : VariableRecord) := rootWarning x.2
def cSignal (z : ClauseRecord) := rootWarning z.2.1 && rootWarning z.2.2

theorem vSignal_meas : Measurable vSignal := rootWarning_measurable.comp measurable_snd

theorem cSignal_meas : Measurable cSignal :=
  (measurable_of_finite fun t : Bool × Bool=>t.1 && t.2).comp
    ((rootWarning_measurable.comp (measurable_fst.comp measurable_snd)).prodMk
      (rootWarning_measurable.comp (measurable_snd.comp measurable_snd)))

theorem vSignal_pos (j : Bool) : variableCavityRecordLaw (vSignal ⁻¹' {j}) ≠ 0 := by
  let m := fun p : WholeHalf=>halfFullKernel p (variableBitEvent j)
  have hm : Measurable m := Kernel.measurable_coe _ ((measurableSet_singleton j).preimage
    rootWarning_measurable)
  intro h
  rw [variableCavityRecordLaw, Measure.compProd_apply
    ((measurableSet_singleton j).preimage vSignal_meas)] at h
  have he : ∀ᵐ p ∂wholeBareLaw,m p = 0 := (lintegral_eq_zero_iff hm).mp h
  have hai : ∀ᵐ p ∂wholeBareLaw,(p 0).val<1 := by
    have hu : Measure.map (fun p : WholeHalf=>p 0) wholeBareLaw=Boundary.prior.toMeasure :=
      wholeBareLaw_readField 0
    have H := Boundary.regular.1
    rw [← hu] at H
    have hM : Measurable (fun p : WholeHalf => p 0) := measurable_pi_apply 0
    exact (ae_map_iff hM.aemeasurable
      (measurableSet_lt measurable_subtypeVal measurable_const)).mp H
  apply halfField_positive_mass
  have hN : ∀ᵐ p ∂wholeBareLaw, ¬0<(p 0).val := by
    filter_upwards [he,hai,halfFullKernel_root_mass] with p hp hi hr
    intro h₀
    have hv : 0 < bitMass (p 0).val j := by
      cases j
      · exact sub_pos.mpr hi
      · exact h₀
    exact (ENNReal.ofReal_pos.mpr hv).ne' ((rawHalf_given_bit p hr j).symm.trans hp)
  rw [ae_iff] at hN
  simpa only [not_not] using hN

theorem split_clause :
    Measure.map (bipartiteSplit : ClauseRecord→VariableRecord×VariableRecord) clauseCavityRecordLaw =
      variableCavityRecordLaw.prod variableCavityRecordLaw := split_compProd_parallel _ _ _ _

theorem cSignal_pos (j : Bool) : clauseCavityRecordLaw (cSignal ⁻¹' {j}) ≠ 0 := by
  have he := congrArg (fun μ : Measure (VariableRecord×VariableRecord)=>
    μ ((vSignal ⁻¹' {j}) ×ˢ (vSignal ⁻¹' {j}))) split_clause
  have hm := (measurableSet_singleton j).preimage vSignal_meas
  rw [Measure.map_apply bipartiteSplit_measurable (hm.prod hm),Measure.prod_prod] at he
  intro hz
  apply mul_ne_zero (vSignal_pos j) (vSignal_pos j)
  rw [← he]
  refine measure_mono_null ?_ hz
  intro z h
  have h₁ : rootWarning z.2.1=j := h.1
  have h₂ : rootWarning z.2.2=j := h.2
  change cSignal z=j
  simp [cSignal,h₁,h₂]

#print axioms vSignal_pos
#print axioms cSignal_pos
end Response.SATModel.ReverseReport
