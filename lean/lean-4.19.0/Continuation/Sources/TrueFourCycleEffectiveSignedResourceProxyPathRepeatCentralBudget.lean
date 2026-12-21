module

public import TrueFourCycleEffectiveSignedResourceProxyPathRepeatCentralScalar
public import TrueFourCycleEffectiveSignedResourceProxyPathArmJointContinuity
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory intervalIntegral
open scoped Classical BigOperators Interval
noncomputable section

theorem effective_proxy_repeat_face_phase_cost_le (p q : ℕ)
    {U V : ℝ} (hU : 0≤U) (hV : 0≤V) :
    effectiveProxyRepeatFacePhaseCost p q U V ≤ min U V*Real.exp (U+V) := by
  let F := fun x => Real.exp x * effectiveFactorialLengthWeight (U-x) (V-x) (p,q)
  have hF : Continuous F := by unfold F effectiveFactorialLengthWeight; fun_prop
  unfold effectiveProxyRepeatFacePhaseCost
  change (∫ x in (0:ℝ)..min U V,F x) ≤ _
  calc
    _ ≤ ∫ x in (0:ℝ)..min U V,Real.exp (U+V) :=
      integral_mono_on (le_min hU hV) (hF.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (by
          intro x hx
          simpa [F] using (effective_proxy_repeat_center_scalar {p} {q}
            (hx.2.trans (min_le_left _ _)) (hx.2.trans (min_le_right _ _))
            (show x≤x+x by linarith only [hx.1])))
    _ = _ := by simp [intervalIntegral.integral_const,smul_eq_mul]

theorem effective_proxy_repeat_spoke_phase_cost_le (p q : ℕ)
    {U V : ℝ} (hU : 0≤U) (hV : 0≤V) :
    effectiveProxyRepeatSpokePhaseCost p q U V ≤ U*V*Real.exp (U+V) := by
  let F := fun x y => Real.exp (min x y) *
    effectiveFactorialLengthWeight (U-x) (V-y) (p,q)
  have hF : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry effectiveFactorialLengthWeight
    fun_prop
  have hA : Continuous (fun x => ∫ y in (0:ℝ)..V,F x y) :=
    continuous_parametric_intervalIntegral_of_continuous (μ:=volume)
      (a₀:=0) hF (s:=fun _=>V) continuous_const
  have hB (x : ℝ) (hx : x∈Set.Icc (0:ℝ) U) :
      (∫ y in (0:ℝ)..V,F x y) ≤ V*Real.exp (U+V) := by
    have hX : Continuous (F x) := by
      unfold F effectiveFactorialLengthWeight
      fun_prop
    calc
      _ ≤ ∫ y in (0:ℝ)..V,Real.exp (U+V) :=
        integral_mono_on hV (hX.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (by
            intro y hy
            simpa [F] using (effective_proxy_repeat_center_scalar {p} {q} hx.2 hy.2
              (show min x y≤x+y from (min_le_left x y).trans
                (le_add_of_nonneg_right hy.1))))
      _ = _ := by simp [intervalIntegral.integral_const,smul_eq_mul]
  unfold effectiveProxyRepeatSpokePhaseCost
  change (∫ x in (0:ℝ)..U,∫ y in (0:ℝ)..V,F x y) ≤ _
  calc
    _ ≤ ∫ x in (0:ℝ)..U,V*Real.exp (U+V) :=
      integral_mono_on hU (hA.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hB
    _ = _ := by
      simp [intervalIntegral.integral_const,smul_eq_mul,mul_assoc]
      exact mul_left_comm _ _ _

#print axioms effective_proxy_repeat_face_phase_cost_le
#print axioms effective_proxy_repeat_spoke_phase_cost_le
end
end JSP960.TrueFourCycle
