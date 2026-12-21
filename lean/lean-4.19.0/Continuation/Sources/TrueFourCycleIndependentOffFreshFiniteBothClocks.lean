module

public import TrueFourCycleIndependentOffFreshNativeSignedClockBridge
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 1100000 in
/-- Both the arm and nonempty trunk are finite on the same actual
scan. Compare with the exponential only after grouping the signed
rates; no loss proportional to an unsigned infinite series. -/
theorem off_fresh_signed_finite_both_clock_truncations
    (S P : ℝ) (hS : 0≤S) (hP : 0≤P) (j J K : ℕ)
    (hShort : ∀ u∈Icc 0 S,|offFreshArmTaylor j u|≤P) :
    let dA := (1/2:ℝ)^J*Real.exp (4*S)
    let dT := (1/2:ℝ)^K*Real.exp (4*S)
    |∫ u in (0:ℝ)..S, (-offFreshArmTaylor K (S-u)) *
        (offFreshArmTaylor J u-offFreshArmTaylor j u)| ≤
      (1+P)/2+dA/2+S*dT*(1+dA+P) := by
  intro dA dT
  let A : ℝ→ℝ := fun u => offFreshArmTaylor J u-offFreshArmTaylor j u
  let F : ℝ→ℝ := fun u => -Real.exp (-2*(S-u))*A u
  let E : ℝ→ℝ := fun u => (-offFreshArmTaylor K (S-u)+Real.exp (-2*(S-u)))*A u
  have hAc : Continuous A := (off_fresh_arm_taylor_continuous _).sub (off_fresh_arm_taylor_continuous _)
  have hFc : Continuous F := by dsimp [F]; fun_prop
  have hEc : Continuous E := by
    have hTc : Continuous (fun u : ℝ => offFreshArmTaylor K (S-u)) :=
      (off_fresh_arm_taylor_continuous _).comp (continuous_const.sub continuous_id)
    dsimp [E]
    fun_prop
  have hPoint (u : ℝ) (hu : u∈Icc 0 S) : |E u|≤dT*(1+dA+P) := by
    have hT := off_fresh_signed_trunk_cut_error S u hu.2 K
    have hTk : |(-offFreshArmTaylor K (S-u))+Real.exp (-2*(S-u))|≤dT := by
      have hT' : |(-offFreshArmTaylor K (S-u))+Real.exp (-2*(S-u))| ≤
          (1/2:ℝ)^K*Real.exp (4*(S-u)) := by simpa only [sub_neg_eq_add] using hT
      refine hT'.trans ?_
      dsimp [dT]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu.1])) (by positivity)
    have hJ' := off_fresh_signed_trunk_cut_error u 0 hu.1 J
    have hJ : |offFreshArmTaylor J u-Real.exp (-2*u)|≤dA := by
      have H : |offFreshArmTaylor J u-Real.exp (-2*u)|≤(1/2:ℝ)^J*Real.exp (4*u) := by
        rw [sub_zero,show -offFreshArmTaylor J u - -Real.exp (-2*u) =
          -(offFreshArmTaylor J u-Real.exp (-2*u)) by ring,abs_neg] at hJ'
        exact hJ'
      exact H.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu.2])) (by positivity))
    have hExp : |Real.exp (-2*u)|≤1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [hu.1])
    have hA : |A u|≤1+dA+P := by
      dsimp [A]
      calc
        _ ≤ |offFreshArmTaylor J u|+|offFreshArmTaylor j u| := by
          simpa only [sub_eq_add_neg,abs_neg] using
            abs_add_le (offFreshArmTaylor J u) (-offFreshArmTaylor j u)
        _ ≤ (|offFreshArmTaylor J u-Real.exp (-2*u)|+|Real.exp (-2*u)|) +
          |offFreshArmTaylor j u| := by
            have h := abs_add_le (offFreshArmTaylor J u-Real.exp (-2*u)) (Real.exp (-2*u))
            rw [sub_add_cancel] at h
            linarith only [h]
        _ ≤ _ := by linarith only [hJ,hExp,hShort u hu]
    dsimp [E]
    rw [abs_mul]
    exact mul_le_mul hTk hA (abs_nonneg _) (by dsimp [dT]; positivity)
  have hIE : |∫ u in (0:ℝ)..S,E u|≤S*dT*(1+dA+P) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hS).trans ?_
    have hCC : Continuous (fun _ : ℝ => dT*(1+dA+P)) := continuous_const
    refine (intervalIntegral.integral_mono_on hS (hEc.abs.intervalIntegrable _ _)
      (hCC.intervalIntegrable _ _) hPoint).trans_eq ?_
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring
  have hEq : (fun u=> (-offFreshArmTaylor K (S-u))*A u)=fun u=>F u+E u := by
    funext u
    dsimp [F,E]
    ring
  change |∫ u in (0:ℝ)..S,(-offFreshArmTaylor K (S-u))*A u|≤_
  rw [hEq,intervalIntegral.integral_add (hFc.intervalIntegrable _ _) (hEc.intervalIntegrable _ _)]
  exact (abs_add_le _ _).trans (add_le_add
    (off_fresh_signed_finite_long_trunk S P hS hP j J hShort) hIE)

#print axioms off_fresh_signed_finite_both_clock_truncations
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
