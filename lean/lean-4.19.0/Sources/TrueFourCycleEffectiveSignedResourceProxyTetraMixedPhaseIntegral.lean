module

public import TrueFourCycleEffectiveSignedResourceProxyTetraTimeBills
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory intervalIntegral
open scoped BigOperators Classical
noncomputable section

/-- Physical mixed phase of a full absolute tetra roster. A true passive
multiplier may be bounded by one, not by the predicted private survival:
the raw row bound (O(A D Q(s))) already pays the proper change of time. -/
theorem effective_proxy_tetra_global_mixed_integral
    {D u A : ℝ} (hD : 0<D) (hu : 0≤u) (hA : 0≤A)
    (R : ℝ→ℝ) (hRc : Continuous R)
    (hR : ∀ s∈Icc 0 (effectiveLinkPhysicalTime D u),
      R s≤2304*A*D*effectiveProxySafeProfile D s) :
    (∫ s in (0:ℝ)..effectiveLinkPhysicalTime D u,R s)/(D*Real.exp (-u))≤
      (2304*A/D)*Real.exp (2*u) := by
  let t:=effectiveLinkPhysicalTime D u
  have ht : 0≤t := by
    unfold t effectiveLinkPhysicalTime
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)
  have hQ := effective_proxy_safe_profile_cont hD
  have H : (∫ s in (0:ℝ)..t, R s) ≤
      ∫ s in (0:ℝ)..t, 2304 * A * D * effectiveProxySafeProfile D s :=
    intervalIntegral.integral_mono_on ht (hRc.intervalIntegrable _ _)
      ((continuous_const.mul hQ).intervalIntegrable _ _) hR
  rw [intervalIntegral.integral_const_mul,effective_proxy_safe_profile_int hD hu] at H
  have hup : Real.exp u-1≤Real.exp u := by linarith
  have h0 : 0<D*Real.exp (-u) := by positivity
  refine (div_le_div_of_nonneg_right H h0.le).trans ?_
  have hx : (2304*A*D)*((Real.exp u-1)/D)≤2304*A*Real.exp u := by
    have E : (2304*A*D)*((Real.exp u-1)/D)=2304*A*(Real.exp u-1) := by
      field_simp [hD.ne']
    rw [E]
    exact mul_le_mul_of_nonneg_left hup (by positivity)
  refine (div_le_div_of_nonneg_right hx h0.le).trans_eq ?_
  have hInv : Real.exp (-u)*Real.exp u=1 := by
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [div_eq_iff h0.ne',show 2*u=u+u by ring,Real.exp_add]
  calc
    _ = (2304*A*Real.exp u)*(Real.exp (-u)*Real.exp u) := by rw [hInv,mul_one]
    _ = _ := by field_simp [hD.ne']

#print axioms effective_proxy_tetra_global_mixed_integral
end
end JSP960.TrueFourCycle

