module

public import TrueFourCycleFreshShortActualBackwardSmall
public import TrueFourCycleFreshShortNativeSignedTransport
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped BigOperators
noncomputable section

/-- An independent absolute debt bound, separate from the signed
main term. A fixed positive horizon pays at most 1+2h for ordinary
unsigned trunk growth, so the single inverse width is preserved. -/
theorem off_fresh_short_backward_debt_integral
    (h δ M B : ℝ) (hh : 0<h) (hδ : 0≤δ) (hM : 0≤M) (hB : 0≤B)
    (loss : ℝ→ℝ) (hI : IntervalIntegrable loss volume 0 (degreeGateNormHorizon h))
    (hLoss : ∀ u∈Icc 0 (degreeGateNormHorizon h),
      loss u≤B*(M/h)*((2*(1+δ)*(degreeGateNormHorizon h-u))*Real.exp 1*
        Real.exp (2*(degreeGateNormHorizon h-u)))) :
    (∫ u in (0:ℝ)..(degreeGateNormHorizon h),loss u)≤
      B*(M/h)*(2*(1+δ))*Real.exp 1*(1+2*h)*(degreeGateNormHorizon h)^2 := by
  let S := degreeGateNormHorizon h
  have hS : 0≤S := by
    change 0≤Real.log (1+2*h)/2
    exact div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hExp : Real.exp (2*S)=1+2*h := by
    rw [show 2*S=Real.log (1+2*h) by change 2*(Real.log (1+2*h)/2)=_; ring,
      Real.exp_log (by positivity)]
  let C := B*(M/h)*(2*(1+δ)*S)*Real.exp 1*(1+2*h)
  have hL (u : ℝ) (hu : u∈Icc 0 S) : loss u≤C := by
    have ht : 0≤S-u := sub_nonneg.mpr hu.2
    have ht' : S-u≤S := sub_le_self _ hu.1
    have he : Real.exp (2*(S-u))≤1+2*h := by
      rw [←hExp]
      exact Real.exp_le_exp.mpr (by linarith only [ht'])
    have hb := mul_le_mul_of_nonneg_left ht' (show 0≤2*(1+δ) by positivity)
    have hF := mul_le_mul (mul_le_mul_of_nonneg_right hb (Real.exp_pos 1).le) he
      (Real.exp_pos _).le (by positivity)
    refine (hLoss u hu).trans ?_
    exact (mul_le_mul_of_nonneg_left hF (show 0≤B*(M/h) by positivity)).trans_eq (by unfold C; ring)
  change (∫ u in (0:ℝ)..S,loss u)≤_
  refine (intervalIntegral.integral_mono_on hS hI
    (continuous_const.intervalIntegrable _ _) hL).trans_eq ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  change S*C=_
  unfold C
  ring

end
end JSP960.TrueFourCycle
