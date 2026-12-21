module

public import TrueFourCycleEffectiveSignedResourceProxyTetraLocalScalar
public import TrueFourCycleEffectiveSignedResourceProxySourceUnits
public import Mathlib.Analysis.SpecialFunctions.Integrals
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
open scoped Interval
noncomputable section

def effectiveProxySafeProfile (D t : ℝ) : ℝ :=
  effectiveLinkPhysicalProfile D (max 0 t)

theorem effective_proxy_safe_profile_cont {D : ℝ} (hD : 0<D) :
    Continuous (effectiveProxySafeProfile D) := by
  unfold effectiveProxySafeProfile effectiveLinkPhysicalProfile
  have h : Continuous (fun t : ℝ=>1+2*D*max 0 t) := by fun_prop
  exact continuous_const.div h.sqrt fun t=>Real.sqrt_ne_zero'.mpr
    (by have H : 0 ≤ max (0:ℝ) t := le_max_left _ _; positivity)

theorem effective_proxy_safe_profile_phase {D u : ℝ} (hD : 0<D) (hu : 0≤u) :
    effectiveProxySafeProfile D (effectiveLinkPhysicalTime D u)=Real.exp (-u) := by
  have ht : 0≤effectiveLinkPhysicalTime D u := by
    unfold effectiveLinkPhysicalTime
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)
  unfold effectiveProxySafeProfile
  rw [max_eq_right ht]
  exact effective_link_physical_profile_time D u hD

theorem effective_proxy_safe_profile_int {D u : ℝ} (hD : 0<D) (hu : 0≤u) :
    (∫ t in (0:ℝ)..effectiveLinkPhysicalTime D u,effectiveProxySafeProfile D t)
      =(Real.exp u-1)/D := by
  let Q := effectiveProxySafeProfile D
  have H := effective_shared_factor_time_change_recovered (h:=D) (a:=0) (b:=u)
    hD Q (effective_proxy_safe_profile_cont hD)
  simp only [effectiveLinkPhysicalTime,mul_zero,Real.exp_zero,sub_self,zero_div] at H
  change (∫ t in (0:ℝ)..effectiveLinkPhysicalTime D u,Q t)=_
  -- Restore the definitional physical time on the right.
  rw [show (Real.exp (2*u)-1)/(2*D)=effectiveLinkPhysicalTime D u by rfl] at H
  rw [H]
  have hI : (∫ s in (0:ℝ)..u,Q (effectiveLinkPhysicalTime D s)/Real.exp (-s)*Real.exp s/D) =
      ∫ s in (0:ℝ)..u,Real.exp s/D := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hu] at hs
    change effectiveProxySafeProfile D (effectiveLinkPhysicalTime D s)/Real.exp (-s)*Real.exp s/D=_
    rw [effective_proxy_safe_profile_phase hD hs.1,div_self (Real.exp_ne_zero _),one_mul]
  change (∫ s in (0:ℝ)..u,Q (effectiveLinkPhysicalTime D s)/Real.exp (-s)*Real.exp s/D)=_
  rw [hI,intervalIntegral.integral_div,integral_exp,Real.exp_zero]

/-- The competitor test uses the one *common* remaining spoke,
hence exactly the Phi(u)/D² time price. -/
theorem effective_proxy_tetra_one_competitor_time {D u : ℝ} (hD : 0<D) (hu : 0≤u) :
    let Q := effectiveProxySafeProfile D
    (∫ t in (0:ℝ)..effectiveLinkPhysicalTime D u,Q t^2*(∫ s in (0:ℝ)..t,Q s)) =
      (Real.exp u-1-u)/D^2 := by
  intro Q
  have hQC : Continuous Q := effective_proxy_safe_profile_cont hD
  have hIC : Continuous (fun t=>∫ s in (0:ℝ)..t,Q s) :=
    effective_proxy_mixed_source_continuous (I:=Unit) (T:=Unit)
      (fun _ s _ _=>Q s) () () (hQC.comp continuous_snd)
  have hRate : Continuous (fun v : ℝ=>Real.exp (2*v)/D) := by fun_prop
  have H := intervalIntegral.integral_comp_mul_deriv
    (f:=effectiveLinkPhysicalTime D) (f':=fun v=>Real.exp (2*v)/D)
    (a:=0) (b:=u) (g:=fun t=>Q t^2*(∫ s in (0:ℝ)..t,Q s))
    (fun v _=>effective_link_physical_time_deriv D v hD) hRate.continuousOn
    ((hQC.pow 2).mul hIC)
  have h0 : effectiveLinkPhysicalTime D 0=0 := by simp [effectiveLinkPhysicalTime]
  rw [h0] at H
  rw [←H]
  have hI : (∫ v in (0:ℝ)..u,
      Q (effectiveLinkPhysicalTime D v)^2*(∫ s in (0:ℝ)..effectiveLinkPhysicalTime D v,Q s)*
          (Real.exp (2*v)/D)) = ∫ v in (0:ℝ)..u,(Real.exp v-1)/D^2 := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hu] at hv
    change effectiveProxySafeProfile D (effectiveLinkPhysicalTime D v)^2*
      (∫ s in (0:ℝ)..effectiveLinkPhysicalTime D v,effectiveProxySafeProfile D s)*(Real.exp (2*v)/D)=_
    rw [effective_proxy_safe_profile_phase hD hv.1,effective_proxy_safe_profile_int hD hv.1]
    have H := effective_proxy_phase_square v
    calc
      _ = (Real.exp v-1)/D^2*(Real.exp (2*v)*Real.exp (-v)^2) := by field_simp [hD.ne']; ring
      _ = _ := by rw [H,mul_one]
  simp only [Function.comp_apply]
  rw [hI,intervalIntegral.integral_div,intervalIntegral.integral_sub (Real.continuous_exp.intervalIntegrable _ _)
    intervalIntegrable_const,integral_exp,Real.exp_zero,intervalIntegral.integral_const]
  simp

#print axioms effective_proxy_tetra_one_competitor_time
end
end JSP960.TrueFourCycle
