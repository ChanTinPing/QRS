module

public import TrueFourCycleEffectiveSharedSpokeSignedClipped
public import TrueFourCycleEffectiveSharedSpokeAllLengths
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section
set_option maxHeartbeats 750000

theorem effective_link_physical_time_zero (h : ℝ) : effectiveLinkPhysicalTime h 0=0 := by
  simp [effectiveLinkPhysicalTime]

theorem effective_link_physical_time_nonneg {h x : ℝ} (hh : 0<h) (hx : 0≤x) :
    0≤effectiveLinkPhysicalTime h x := by
  unfold effectiveLinkPhysicalTime
  exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)

theorem effective_continuous_fixed_interval_parameter
    (f : ℝ→ℝ→ℝ) (hf : Continuous (Function.uncurry f))
    {a b : ℝ} (hab : a≤b) :
    Continuous (fun x=>∫ y in a..b,f x y) := by
  simp_rw [intervalIntegral.integral_of_le hab, ←integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous (μ:=volume) hf isCompact_Icc

/-- The two physical marks live on separate clocks. Changing each
clock contributes its own Jacobian, before either signed arm is
summed or any absolute value is taken. -/
theorem effective_two_physical_clocks_change {h A B : ℝ}
    (hh : 0<h) (hB : 0≤B) (f : ℝ→ℝ→ℝ) (hf : Continuous (Function.uncurry f)) :
    (∫ x in ((0:ℝ))..effectiveLinkPhysicalTime h A,∫ y in ((0:ℝ))..effectiveLinkPhysicalTime h B,f x y) =
      ∫ a in ((0:ℝ))..A,∫ b in ((0:ℝ))..B,
        effectiveLinkPhaseRate h a*effectiveLinkPhaseRate h b *
          f (effectiveLinkPhysicalTime h a) (effectiveLinkPhysicalTime h b) := by
  let t := effectiveLinkPhysicalTime h
  let d := effectiveLinkPhaseRate h
  have ht0 : t 0=0 := effective_link_physical_time_zero h
  have hDer (z : ℝ) : HasDerivAt t (d z) z := effective_link_physical_time_deriv h z hh
  have hDc := effective_phase_rate_continuous h
  have hInner : Continuous (fun x=>∫ y in ((0:ℝ))..t B,f x y) :=
    effective_continuous_fixed_interval_parameter f hf (effective_link_physical_time_nonneg hh hB)
  change (∫ x in ((0:ℝ))..t A,∫ y in ((0:ℝ))..t B,f x y) = _
  have hX := intervalIntegral.integral_comp_mul_deriv
    (a:=0) (b:=A) (fun x _=>hDer x) hDc.continuousOn hInner
  rw [ht0] at hX
  rw [←hX]
  simp only [Function.comp_apply]
  apply intervalIntegral.integral_congr
  intro a _
  have hF : Continuous (fun y=>f (t a) y) := hf.comp (continuous_const.prodMk continuous_id)
  have hY := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=B)
    (fun y _=>hDer y) hDc.continuousOn hF
  rw [ht0] at hY
  dsimp only
  rw [←hY,←intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro b _
  change f (t a) (t b)*d b*d a=d a*d b*f (t a) (t b)
  ring

#print axioms effective_two_physical_clocks_change
end
end JSP960.TrueFourCycle
