module

public import SATEnergyCoherentShapeVariance
public import SATEnergyTrueConditionalVarianceDecay
@[expose] public section

/-! Stationary endogeny on the real physical bare tree (ENDOGENY §1):
the actual AV field is determined by all finite discrete bare shape
records. No claim is made about speed of the nonstationary orbit. -/
noncomputable section
open scoped Classical ENNReal Topology BigOperators
open MeasureTheory Filter Set Function Response.ER
namespace Response.SATModel.EnergyBridge

theorem coherent_conditionalVariance_decay (n : ℕ) :
    (∫ p, (finiteReadMean coherentHalfLaw (coherentBareRead n) coherentRoot
      (coherentBareRead n p)-coherentRoot p)^2 ∂coherentHalfLaw) ≤
      (996/1000:ℝ)^n * (5/2) := by
  have h := coherentRoot_conditionalVariance_decomp n
  rw [← ofReal_integral_eq_lintegral_ofReal (coherentRoot_conditionalVariance_integrable n)
    (.of_forall fun _ => sq_nonneg _)] at h
  have hB := true_window_conditionalVariance_decay n
  rw [← h] at hB
  have hc : ENNReal.ofReal (996/1000:ℝ) = (996/1000:ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<1000)]
    norm_num
  have T : ENNReal.ofReal ((996/1000:ℝ)^n*(5/2)) = (996/1000:ℝ≥0∞)^n*5*(2:ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤996/1000),hc,
      ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
    simp only [ENNReal.ofReal_ofNat,div_eq_mul_inv,mul_assoc]
  rw [← T] at hB
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hB

theorem real_stationary_bare_endogeny :
    coherentRoot =ᵐ[coherentHalfLaw]
      coherentHalfLaw[coherentRoot | (inferInstance : MeasurableSpace ((n : ℕ)→BareShape n)).comap
        (fun p n => coherentBareRead n p)] := by
  have hi : Integrable coherentRoot coherentHalfLaw :=
    uniformBound_integrable coherentHalfLaw coherentRoot coherentRoot_measurable coherentRoot_bound
  apply field_eq_fullRead_of_variance_limit coherentBareRead coherentBareRead_measurable
    coherentBareRead_nested coherentHalfLaw coherentRoot hi coherentRoot_bound coherentRoot_conditionalVariance_integrable
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤996/1000)
    (by norm_num : (996/1000:ℝ)<1)).mul_const (5/2:ℝ)
  simp only [zero_mul] at hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun n => integral_nonneg fun _ => sq_nonneg _) coherent_conditionalVariance_decay

#print axioms coherent_conditionalVariance_decay
#print axioms real_stationary_bare_endogeny
end Response.SATModel.EnergyBridge
