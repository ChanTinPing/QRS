module

public import TrueFourCycleEffectiveRelativeCoreParent
public import TrueFourCycleEffectiveMixedPhysicalBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section

theorem effective_core_hit_time_integral {h U A : ℝ}
    (hh : 0<h) (hU : 0≤U)
    (F H : ℝ→ℝ) (hF : Continuous F) (hH : Continuous H)
    (hBound : ∀ v∈Icc 0 U,|F (effectiveLinkPhysicalTime h v)|≤
      A*(Real.exp (-v))^2*H v) :
    |∫ s in (0:ℝ)..effectiveLinkPhysicalTime h U,F s| ≤ (A/h)*∫ v in (0:ℝ)..U,H v := by
  have hRate : Continuous (fun v : ℝ=>Real.exp (2*v)/h) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const _
  have hComp : Continuous (effectiveLinkPhysicalTime h) := by
    unfold effectiveLinkPhysicalTime
    fun_prop
  have hSub := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=U)
    (f:=effectiveLinkPhysicalTime h) (f':=fun v=>Real.exp (2*v)/h) (g:=F) 
    (fun u _=>effective_link_physical_time_deriv h u hh) hRate.continuousOn hF
  have h0 : effectiveLinkPhysicalTime h 0=0 := by simp [effectiveLinkPhysicalTime]
  rw [h0] at hSub
  rw [←hSub]
  refine (intervalIntegral.abs_integral_le_integral_abs hU).trans ?_
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hU
  · exact ((hF.comp hComp).mul hRate).abs.intervalIntegrable _ _
  · exact (continuous_const.mul hH).intervalIntegrable _ _
  · intro v hv
    change |F (effectiveLinkPhysicalTime h v)*(Real.exp (2*v)/h)|≤(A/h)*H v
    have hE : (Real.exp (-v))^2*Real.exp (2*v)=1 := by
      rw [sq,←Real.exp_add,←Real.exp_add,show -v + -v + 2*v = 0 by ring,Real.exp_zero]
    rw [abs_mul,abs_of_nonneg (div_nonneg (Real.exp_nonneg _) hh.le)]
    refine (mul_le_mul_of_nonneg_right (hBound v hv) (div_nonneg (Real.exp_nonneg _) hh.le)).trans_eq ?_
    calc
      _ = (A/h)*((Real.exp (-v))^2*Real.exp (2*v))*H v := by ring
      _ = _ := by rw [hE,mul_one]

#print axioms effective_core_hit_time_integral
end
end JSP960.TrueFourCycle

