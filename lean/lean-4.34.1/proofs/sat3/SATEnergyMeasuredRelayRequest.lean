module

public import SATEnergyMeasuredRelayBound
@[expose] public section

/-!
# Integrable measured one-round budget

Given the real one-round request union bound, the calibrated relay and
the geometric soft-mass envelope suffice for the expected request
bound. In particular the input integrability conditions are automatic
even if the witness itself is unbounded near field one.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge
open MeasureTheory Filter Response.SATModel
namespace NorthRoundState

variable {Ω : Type*} [MeasurableSpace Ω] (T : NorthRoundState Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]

def witness (s : Ω) := northWitnessEval (T.U s)
def roundOperator (s : Ω) := T.response μ (3*avDensity) (T.U s)

theorem measWitness : Measurable T.witness := by
  unfold witness northWitnessEval
  exact Measurable.tsum (fun n => measurable_const.mul (T.measU.pow_const n))

theorem measRoundOperator : Measurable (T.roundOperator μ) := by
  have he (s : Ω) : T.roundOperator μ s = ∑' n,
      ((3*avDensity)*(∫ x,T.softCoeff n x ∂μ)*(∫ z,T.siblingCoeff n z ∂μ))*(T.U s)^n :=
    T.response_coefficients μ _ _ (T.U_range s)
  rw [show T.roundOperator μ = _ from funext he]
  exact Measurable.tsum (fun n => measurable_const.mul (T.measU.pow_const n))

theorem witness_times_request {G : Ω → ℝ} (hg : ∀ s, G s ∈ Set.Icc 0 (T.C s)) (s : Ω) :
    T.witness s*G s ∈ Set.Icc 0 1 := by
  have hw := (northWitnessEval_range (T.U_range s)).1
  have hC : T.witness s*T.C s ≤ 1 := northWitness_times_C (T.armA s) (T.armD s)
  exact ⟨mul_nonneg (by exact le_trans (by norm_num) hw) (hg s).1,
    (mul_le_mul_of_nonneg_left (hg s).2 (by exact le_trans (by norm_num) hw)).trans hC⟩

theorem actual_AV_request_bound (cal : T.Calibrated μ)
    {G : Ω → ℝ} (hG : Measurable G) (hg : ∀ s, G s ∈ Set.Icc 0 (T.C s))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (step : (∫ s,T.witness s*G s ∂μ) ≤ (δ/2)*(∫ s,T.witness s*T.C s ∂μ)+
      ∫ s,G s*T.roundOperator μ s ∂μ) :
    (∫ s,G s ∂μ) ≤ δ/(2*(1-(97/100:ℝ))) := by
  have hH (s : Ω) : 1 ≤ T.witness s := (northWitnessEval_range (T.U_range s)).1
  have hB (s : Ω) : T.roundOperator μ s ≤ (97/100:ℝ)*T.witness s :=
    T.actual_AV_response_le μ cal (T.U_range s)
  have hB0 (s : Ω) : 0 ≤ T.roundOperator μ s :=
    T.response_nonneg μ _ _ (mul_nonneg (by norm_num) Boundary.density_pos.le) (T.U_range s)
  have hHC (s : Ω) : T.witness s*T.C s ≤ 1 := northWitness_times_C (T.armA s) (T.armD s)
  have iG := integrable_unit_variable μ hG (fun s => ⟨(hg s).1,(hg s).2.trans (T.C_range s).2⟩)
  have iHC := integrable_unit_variable μ (T.measWitness.mul T.measC)
    (T.witness_times_request (G := T.C) (fun s => ⟨(T.C_range s).1,le_rfl⟩))
  have iHG := integrable_unit_variable μ (T.measWitness.mul hG) (T.witness_times_request hg)
  have iGB := integrable_unit_variable μ (hG.mul (T.measRoundOperator μ)) (fun s => by
    refine ⟨mul_nonneg (hg s).1 (hB0 s),?_⟩
    calc
      _ ≤ G s*((97/100:ℝ)*T.witness s) := mul_le_mul_of_nonneg_left (hB s) (hg s).1
      _ ≤ G s*T.witness s := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (le_trans (by norm_num) (hH s)) (by norm_num)) (hg s).1
      _ ≤ 1 := by rw [mul_comm]; exact (T.witness_times_request hg s).2)
  exact measured_weighted_request_bound μ T.witness T.C G (T.roundOperator μ)
    (Eventually.of_forall hH) (Eventually.of_forall (fun s => (hg s).1))
    (Eventually.of_forall hHC) (Eventually.of_forall hB)
    iG iHC iHG iGB hδ (by norm_num) step

end NorthRoundState
#print axioms NorthRoundState.witness_times_request
#print axioms NorthRoundState.actual_AV_request_bound
end Response.SATModel.EnergyBridge
