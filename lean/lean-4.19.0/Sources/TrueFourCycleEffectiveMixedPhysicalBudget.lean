module

public import TrueFourCycleEffectiveLinkTimeRecovered
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
noncomputable section

/-- The one-gate mixed envelope has only the two shorter-horizon
survivals inside this time integral. Their Q² factor cancels the actual
physical-to-log-time Jacobian. This is the h⁻¹ gain in the mixed source;
it is not obtained by dividing a raw early error by the final survival. -/
theorem effective_mixed_physical_to_normalized_budget
    {h U A : ℝ} (hh : 0<h) (hU : 0≤U) (hA : 0≤A)
    (G : ℝ→ℝ) (hG : Continuous G)
    (hBound : ∀ v∈Icc 0 U,
      G (effectiveLinkPhysicalTime h v)≤A*(Real.exp (-v))^2*Real.exp (U+v)) :
    (∫ t in (0:ℝ)..effectiveLinkPhysicalTime h U,G t)≤(A/h)*Real.exp (2*U) := by
  have hRate : Continuous (fun u : ℝ=>Real.exp (2*u)/h) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const _
  have h0 : effectiveLinkPhysicalTime h 0=0 := by
    simp [effectiveLinkPhysicalTime]
  have hSub := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=U)
    (f:=effectiveLinkPhysicalTime h) (f':=fun u=>Real.exp (2*u)/h) (g:=G)
    (fun u _=>effective_link_physical_time_deriv h u hh) hRate.continuousOn hG
  rw [h0] at hSub
  rw [←hSub]
  calc
    _ ≤ ∫ v in (0:ℝ)..U,(A/h)*Real.exp (U+v) := by
      apply integral_mono_on hU
      · exact ((hG.comp (by unfold effectiveLinkPhysicalTime; fun_prop : Continuous (effectiveLinkPhysicalTime h))).mul hRate).intervalIntegrable _ _
      · exact ((show Continuous (fun _ : ℝ => A/h) from continuous_const).mul (Real.continuous_exp.comp (continuous_const.add continuous_id))).intervalIntegrable _ _
      · intro v hv
        dsimp only [Function.comp_apply]
        refine (mul_le_mul_of_nonneg_right (hBound v hv) (div_nonneg (Real.exp_pos _).le hh.le)).trans_eq ?_
        have ht : (Real.exp (-v))^2*Real.exp (2*v)=1 := by
          rw [pow_two,←Real.exp_add,←Real.exp_add]
          convert Real.exp_zero using 1
          ring
        calc
          _ = (A/h)*Real.exp (U+v)*((Real.exp (-v))^2*Real.exp (2*v)) := by ring
          _ = _ := by rw [ht,mul_one]
    _ = (A/h)*Real.exp U*(Real.exp U-1) := by
      simp_rw [Real.exp_add,←mul_assoc]
      rw [intervalIntegral.integral_const_mul,integral_exp,Real.exp_zero]
    _ ≤ (A/h)*Real.exp (2*U) := by
      rw [show 2*U=U+U by ring,Real.exp_add]
      calc
        _ ≤ (A/h)*Real.exp U*Real.exp U := mul_le_mul_of_nonneg_left
          (sub_le_self _ (by norm_num)) (mul_nonneg (div_nonneg hA hh.le) (Real.exp_pos _).le)
        _ = _ := by ring

#print axioms effective_mixed_physical_to_normalized_budget
end
end JSP960.TrueFourCycle
