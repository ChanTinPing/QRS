module

public import TrueFourCycleEffectiveSignedResourceProxyPathPhaseMajorant
public import TrueFourCycleEffectiveSignedResourceProxyPathArmParamMeasurable
public import TrueFourCycleEffectiveSharedSpokeBoundaryEnvelope
public import TrueFourCycleEffectiveSignedResourceProxyPositiveSpokeBoundary
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral JSP960.BookPrivateCavity
open scoped Interval
noncomputable section

set_option maxHeartbeats 3600000 in
/-- An empty arm imposes its fixed endpoint deadline on the shared
spoke. Use covariance ≤ that endpoint's survival, without dividing
by a small survival or introducing a second named mark. -/
theorem effective_proxy_boundary_spoke_positive {k : ℕ}
    (m r : Measure ℝ) [IsProbabilityMeasure m] [IsProbabilityMeasure r]
    (w : Fin k→ℝ→ℝ) (hW : ∀ i,Measurable (w i))
    (hB : ∀ i t,0≤w i t ∧ w i t≤1)
    {D U κ P s : ℝ} (hD : 0<D) (hU : 0≤U) (hκ : 0≤κ)
    (hP : 0≤P ∧ P≤1) (ht : effectiveLinkPhysicalTime D U≤1)
    (hR : ∀ a∈Icc 0 (effectiveLinkPhysicalTime D U),
      offLifetimeTail r a≤κ*effectiveProxySafeProfile D a)
    (hQ : ∀ i,∀ a∈Icc 0 (effectiveLinkPhysicalTime D U),
      w i a≤κ^2*effectiveProxySafeProfile D a^2) :
    let t := effectiveLinkPhysicalTime D U
    let A := fun a=>effectivePathSpokeCov m a s*offLifetimeTail r a*
      (P*effectiveUniformArmMass w a t)
    |∫ a in (0:ℝ)..t,A a|≤
      ∫ x in (0:ℝ)..U,
        (P*offLifetimeTail m s)*((κ^2)^k*κ/D^(k+1))*
          (Real.exp x*((U-x)^k/(k.factorial:ℝ))) := by
  intro t A
  let φ := effectiveLinkPhysicalTime D
  let G := fun x=>(P*offLifetimeTail m s)*((κ^2)^k*κ/D^(k+1))*
    (Real.exp x*((U-x)^k/(k.factorial:ℝ)))
  have hφ : Monotone φ := by
    intro a b hab
    unfold φ effectiveLinkPhysicalTime
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) 1) (by positivity)
  have hφ0 : φ 0=0 := by simp [φ,effectiveLinkPhysicalTime]
  have ht0 : 0≤t := hφ0 ▸ hφ hU
  have hGC : Continuous G := by unfold G;fun_prop
  have hMeas : Measurable A := by
    have hm := effective_offLifetimeTail_measurable m
    have hmax := hm.comp ((continuous_id.max (continuous_const (y:=s))).measurable)
    have hmin := hm.comp ((continuous_id.min (continuous_const (y:=s))).measurable)
    unfold A effectivePathSpokeCov
    exact ((hmax.mul (measurable_const.sub hmin)).mul
      (effective_offLifetimeTail_measurable r)).mul
      (measurable_const.mul (effective_proxy_uniform_arm_param_measurable w hW t))
  have ha (a : ℝ) : 0≤A a ∧ A a≤1 := by
    have H := effective_spoke_cov_nonnegative_le_either m a s
    have R := effective_lifetime_tail_bounds r a
    have M := effective_lifetime_tail_bounds m s
    have X := effective_proxy_uniform_arm_unit w hW hB a t
    have hPA := mul_nonneg hP.1 X.1
    exact ⟨mul_nonneg (mul_nonneg H.1 R.1) hPA,
      ((mul_le_of_le_one_left hPA (((mul_le_of_le_one_left R.1 (H.2.2.trans M.2)).trans R.2))).trans (((mul_le_of_le_one_left X.1 hP.2).trans X.2)))⟩
  have hAI : IntervalIntegrable A volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    exact (integrable_const (1:ℝ)).mono' hMeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (ha x).1];exact (ha x).2)
  apply effective_proxy_phase_integral_majorant hD hU ht A G hAI hGC
  intro x hx
  have hxt : φ x∈Icc 0 t := ⟨hφ0 ▸ hφ hx.1,hφ hx.2⟩
  have hC := effective_spoke_cov_nonnegative_le_either m (φ x) s
  have hr := hR (φ x) hxt
  rw [effective_proxy_safe_profile_phase hD hx.1] at hr
  have H := effective_proxy_uniform_arm_dominated k hD hx.1 hx.2 ht w hW hB
    (fun i a ha=>hQ i a ⟨hxt.1.trans ha.1,ha.2⟩)
  rw [abs_of_nonneg (ha _).1]
  have hRR := effective_lifetime_tail_bounds r (φ x)
  have M := effective_lifetime_tail_bounds m s
  have HB := mul_le_mul
    (mul_le_mul (mul_le_mul hC.2.2 hr hRR.1 M.1)
      (mul_le_mul_of_nonneg_left H.2 hP.1) (mul_nonneg hP.1 H.1)
      (mul_nonneg M.1 (hRR.1.trans hr)))
    (show Real.exp (2*x)/D≤Real.exp (2*x)/D from le_rfl)
    (by positivity) (mul_nonneg (mul_nonneg M.1 (mul_nonneg hκ (Real.exp_pos _).le))
      (mul_nonneg hP.1 (H.1.trans H.2)))
  refine HB.trans_eq ?_
  have hE : Real.exp (-x)*Real.exp (2*x)=Real.exp x := by
    rw [←Real.exp_add]
    congr 1
    ring
  have hk : (k.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero k
  unfold G
  rw [pow_succ D k]
  calc
    _ = (P*offLifetimeTail m s)*((κ^2)^k*κ/(D^k*D))*
      ((Real.exp (-x)*Real.exp (2*x))*((U-x)^k/(k.factorial:ℝ))) := by
        field_simp [hD.ne',hk]
    _ = _ := by rw [hE]

#print axioms effective_proxy_boundary_spoke_positive
end
end JSP960.TrueFourCycle
