module

public import SATReverseBitDefects
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}

def stepError (K : HalfReader d) (s : Bool) :=
  if s then ∫⁻ c,cExcess K (literalClauseLabel d c) ∂clauseCavityRecordLaw
  else ∫⁻ v,vExcess K (literalVariableLabel d v) ∂variableCavityRecordLaw

theorem FullReader.stepError_bound (E : FullReader Γ) (K : HalfReader d) (s : Bool) :
    baseFactor * (spanFactor s * stepError K s) ≤
      2 * payAt (canonical K s) (E.regenerate (canonical K) s) := by
  change _ ≤ 2 * ∫⁻ a,loopError E K s a ∂realSignedSocketIntensity d
  rw [common_integral d (loopError E K s),mul_left_comm (2:ℝ≥0∞) baseFactor]
  apply mul_le_mul_right
  cases s
  · have hv : Measurable (fun v=>vExcess K (literalVariableLabel d v)) :=
      (measurable_of_countable (vExcess K)).comp (literalVariableLabel_measurable d)
    rw [stepError,ite_eq_right (by decide),←lintegral_const_mul _ hv,
      lintegral_prod _ (paidPoint_meas d (loopError E K false)).aemeasurable,
      ←lintegral_const_mul _ (paidPoint_meas d (loopError E K false)).lintegral_prod_right']
    exact lintegral_mono_ae ((positive_cell variableCavityRecordLaw
      (literalVariableLabel_measurable d)).mono (fun v=>E.vExcess_le K v))
  · have hc : Measurable (fun c=>cExcess K (literalClauseLabel d c)) :=
      (measurable_of_countable (cExcess K)).comp (literalClauseLabel_measurable d)
    rw [stepError,ite_eq_left rfl,←lintegral_const_mul _ hc,
      lintegral_prod_symm' _ (paidPoint_meas d (loopError E K true)),
      ←lintegral_const_mul _ (paidPoint_meas d (loopError E K true)).lintegral_prod_left']
    exact lintegral_mono_ae ((positive_cell clauseCavityRecordLaw
      (literalClauseLabel_measurable d)).mono (fun c=>E.cExcess_le K c))

#print axioms FullReader.stepError_bound
end Response.SATModel.ReverseReport
