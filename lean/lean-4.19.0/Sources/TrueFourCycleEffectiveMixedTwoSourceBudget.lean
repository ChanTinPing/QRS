module

public import TrueFourCycleEffectiveMixedPhysicalBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section

/-- A roster estimate at fixed outer phase. Both summands must use the same
physical-time parameter before the change of measure. -/
theorem effective_mixed_two_source_normalized_budget
    {h U A : ℝ} (hh : 0<h) (hU : 0≤U)
    (P C : ℝ→ℝ) (hP : Continuous P) (hC : Continuous C)
    (hBound : ∀ v∈Icc 0 U,
      P (effectiveLinkPhysicalTime h v)+2*Real.exp (-U)*C (effectiveLinkPhysicalTime h v) ≤
        A*h*Real.exp (-U)*(Real.exp (-v))^2*Real.exp (2*U)) :
    (∫ t in (0:ℝ)..effectiveLinkPhysicalTime h U,
      (P t+2*Real.exp (-U)*C t)/(h*Real.exp (-U))) ≤
        (A/h)*U*Real.exp (2*U) := by
  have hDen : 0 < h*Real.exp (-U) := mul_pos hh (Real.exp_pos _)
  let G : ℝ → ℝ := fun t => (P t+2*Real.exp (-U)*C t)/(h*Real.exp (-U))
  have hG : Continuous G := (hP.add (continuous_const.mul hC)).div_const _
  have hRate : Continuous (fun v : ℝ=>Real.exp (2*v)/h) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const _
  have hSub := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=U)
    (f:=effectiveLinkPhysicalTime h) (f':=fun v=>Real.exp (2*v)/h) (g:=G)
    (fun u _=>effective_link_physical_time_deriv h u hh) hRate.continuousOn hG
  have h0 : effectiveLinkPhysicalTime h 0=0 := by simp [effectiveLinkPhysicalTime]
  rw [h0] at hSub
  change (∫ t in (0:ℝ)..effectiveLinkPhysicalTime h U,G t) ≤ _
  rw [←hSub]
  have hComp : Continuous (effectiveLinkPhysicalTime h) := by
    unfold effectiveLinkPhysicalTime
    fun_prop
  calc
    _ ≤ ∫ _ in (0:ℝ)..U,(A/h)*Real.exp (2*U) := by
      apply integral_mono_on hU
      · exact ((hG.comp hComp).mul hRate).intervalIntegrable _ _
      · exact continuous_const.intervalIntegrable _ _
      · intro v hv
        have hRaw : G (effectiveLinkPhysicalTime h v)≤A*(Real.exp (-v))^2*Real.exp (2*U) := by
          apply (div_le_iff₀ hDen).mpr
          convert hBound v hv using 1; ring
        refine (mul_le_mul_of_nonneg_right hRaw (div_nonneg (Real.exp_pos _).le hh.le)).trans_eq ?_
        have hE : (Real.exp (-v))^2*Real.exp (2*v)=1 := by
          rw [sq,←Real.exp_add,←Real.exp_add,show -v + -v + 2*v = 0 by ring,Real.exp_zero]
        calc
          _ = (A/h)*Real.exp (2*U)*((Real.exp (-v))^2*Real.exp (2*v)) := by ring
          _ = _ := by rw [hE,mul_one]
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [sub_zero,smul_eq_mul]; ring

#print axioms effective_mixed_two_source_normalized_budget
end
end JSP960.TrueFourCycle

