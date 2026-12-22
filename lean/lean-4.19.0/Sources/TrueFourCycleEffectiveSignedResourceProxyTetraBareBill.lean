module

public import TrueFourCycleEffectiveSignedResourceProxyTetraCompetitiveIntegrals
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
open scoped Interval
noncomputable section

theorem effective_proxy_tetra_bare_time {D u : ℝ} (hD : 0<D) (hu : 0≤u) :
    let Q := effectiveProxySafeProfile D
    (∫ t in (0:ℝ)..effectiveLinkPhysicalTime D u,Q t^2)=u/D := by
  intro Q
  have hQ : Continuous Q := effective_proxy_safe_profile_cont hD
  have H := effective_ordinary_lifetime_time_change_recovered (h:=D) (a:=0) (b:=u) hD Q Q hQ hQ
  have h0 : effectiveLinkPhysicalTime D 0=0 := by simp [effectiveLinkPhysicalTime]
  rw [h0] at H
  simp only [sq]
  rw [H]
  have h1 : (∫ s in (0:ℝ)..u,(Q (effectiveLinkPhysicalTime D s)/Real.exp (-s)*
    (Q (effectiveLinkPhysicalTime D s)/Real.exp (-s)))/D) = ∫ _ in (0:ℝ)..u,(1/D : ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hu] at hs
    change (Q (effectiveLinkPhysicalTime D s) / Real.exp (-s) *
      (Q (effectiveLinkPhysicalTime D s) / Real.exp (-s))) / D = 1 / D
    rw [show Q (effectiveLinkPhysicalTime D s)=Real.exp (-s) from effective_proxy_safe_profile_phase hD hs.1,
      div_self (Real.exp_ne_zero _),one_mul]
  rw [h1,intervalIntegral.integral_const]
  simp [div_eq_mul_inv]

theorem effective_proxy_tetra_bare_upper {D u : ℝ} (hD : 0<D) (hu : 0≤u)
    (M : ℝ→ℝ) (hMc : Continuous M)
    (hM : ∀ x∈Icc 0 (effectiveLinkPhysicalTime D u),M x≤4*effectiveProxySafeProfile D x^2) :
    (∫ x in (0:ℝ)..effectiveLinkPhysicalTime D u,M x)≤4*u/D := by
  have ht : 0≤effectiveLinkPhysicalTime D u := by
    unfold effectiveLinkPhysicalTime
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)
  have hQ := effective_proxy_safe_profile_cont hD
  refine (intervalIntegral.integral_mono_on ht (hMc.intervalIntegrable _ _)
    ((continuous_const.mul (hQ.pow 2)).intervalIntegrable _ _) hM).trans_eq ?_
  change (∫ x in (0:ℝ)..effectiveLinkPhysicalTime D u, 4 * effectiveProxySafeProfile D x ^ 2) = _
  rw [intervalIntegral.integral_const_mul,effective_proxy_tetra_bare_time hD hu]
  ring

#print axioms effective_proxy_tetra_bare_time
#print axioms effective_proxy_tetra_bare_upper
end
end JSP960.TrueFourCycle
