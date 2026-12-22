module

public import TrueFourCycleEffectiveSignedResourceProxyPathPhaseMajorant
public import TrueFourCycleEffectiveSignedResourceProxyPathArmParamMeasurable
public import TrueFourCycleEffectiveSignedResourceProxyTetraMarkClip
public import TrueFourCycleEffectiveSignedResourceProxyPathSharedFaceCentre
public import TrueFourCycleEffectiveSignedResourceProxyPositiveMarkSeries
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset intervalIntegral JSP960.BookPrivateCavity
open scoped BigOperators Interval Classical
noncomputable section

set_option maxHeartbeats 7500000 in
/-- The literal one-shared-name joint probability on a physical path.
The two ordinary arms contribute their true factorials and the one
shared rim is paid once. The two outer life factors are not charged
to the central clock. -/
theorem effective_proxy_path_shared_mark_positive {L : ℕ} (j : Fin L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    {D U V κ : ℝ} (hD : 0<D) (hU : 0≤U) (hV : 0≤V) (hκ : 0≤κ)
    (ht : effectiveLinkPhysicalTime D U≤1) (hs : effectiveLinkPhysicalTime D V≤1)
    (hQ : ∀ e,∀ t∈Set.Icc (0:ℝ) 1,offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    let J := (((Measure.pi fun _ : Fin L=>clockMeasure).prod (Measure.pi ν))
      (EffectiveJointProbeEvent (j.val+1) (j.rev.val+1) t s)).toReal
    J ≤ ∫ x in (0:ℝ)..min U V,
      (offLifetimeTail (ν (.inl 0)) t*offLifetimeTail (ν (.inl (Fin.last L))) s)*
      ((κ^2)^(j.val+j.rev.val)*κ/D^L)*
      (Real.exp x*effectiveFactorialLengthWeight (U-x) (V-x) (j.val,j.rev.val)) := by
  intro t s J
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let φ := effectiveLinkPhysicalTime D
  let W := min U V
  let wL := effectiveLeftRimWeight j ν
  let wR := effectiveRightRimWeight j ν
  let P := offLifetimeTail (ν (.inl 0)) t
  let Q := offLifetimeTail (ν (.inl (Fin.last L))) s
  let f := fun y=>offLifetimeTail (ν (.inr j)) y *
    (P*effectiveUniformArmMass wL y t)*(Q*effectiveUniformArmMass wR y s)
  have hφ : StrictMono φ := by
    intro x y hxy
    unfold φ effectiveLinkPhysicalTime
    exact div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.mpr (by linarith)) 1)
      (by positivity)
  have hφ0 : φ 0=0 := by simp [φ,effectiveLinkPhysicalTime]
  have hW : 0≤W := le_min hU hV
  have hMin : φ W=min t s := by
    change φ (min U V)=min (φ U) (φ V)
    rcases le_total U V with h|h
    · rw [min_eq_left h,min_eq_left (hφ.monotone h)]
    · rw [min_eq_right h,min_eq_right (hφ.monotone h)]
  have hB : φ W∈Set.Icc (0:ℝ) 1 :=
    ⟨hφ0 ▸ hφ.monotone hW,(hφ.monotone (min_le_left _ _)).trans ht⟩
  have hLMeas (i : Fin j.val) : Measurable (wL i) :=
    (effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _)
  have hRMeas (i : Fin j.rev.val) : Measurable (wR i) :=
    (effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _)
  have hLB (i : Fin j.val) (y : ℝ) : 0≤wL i y ∧ wL i y≤1 := by
    have A := effective_lifetime_tail_bounds (ν (.inl (i.castLE j.isLt.le).succ)) y
    have B := effective_lifetime_tail_bounds (ν (.inr (i.castLE j.isLt.le))) y
    exact ⟨mul_nonneg A.1 B.1,((mul_le_of_le_one_left B.1 A.2).trans B.2)⟩
  have hRB (i : Fin j.rev.val) (y : ℝ) : 0≤wR i y ∧ wR i y≤1 := by
    have A := effective_lifetime_tail_bounds (ν (.inl (i.castLE j.rev.isLt.le).succ.rev)) y
    have B := effective_lifetime_tail_bounds (ν (.inr (i.castLE j.rev.isLt.le).rev)) y
    exact ⟨mul_nonneg A.1 B.1,((mul_le_of_le_one_left B.1 A.2).trans B.2)⟩
  have hP := effective_lifetime_tail_bounds (ν (.inl 0)) t
  have hQ' := effective_lifetime_tail_bounds (ν (.inl (Fin.last L))) s
  have hBf (x : ℝ) : 0≤f x ∧ f x≤1 := by
    have hTL := effective_proxy_uniform_arm_unit wL hLMeas hLB x t
    have hTR := effective_proxy_uniform_arm_unit wR hRMeas hRB x s
    have hRim := effective_lifetime_tail_bounds (ν (.inr j)) x
    have hL0 := mul_nonneg hP.1 hTL.1
    have hR0 := mul_nonneg hQ'.1 hTR.1
    have hL1 := ((mul_le_of_le_one_left hTL.1 hP.2).trans hTL.2)
    have hR1 := ((mul_le_of_le_one_left hTR.1 hQ'.2).trans hTR.2)
    exact ⟨mul_nonneg (mul_nonneg hRim.1 hL0) hR0,
      ((mul_le_of_le_one_left hR0 (((mul_le_of_le_one_left hL0 hRim.2).trans hL1))).trans hR1)⟩
  have hFM : Measurable f :=
    ((effective_offLifetimeTail_measurable _).mul
      (measurable_const.mul (effective_proxy_uniform_arm_param_measurable wL hLMeas t))).mul
        (measurable_const.mul (effective_proxy_uniform_arm_param_measurable wR hRMeas s))
  have hFI : IntervalIntegrable f volume 0 (φ W) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hφ0 ▸ hφ.monotone hW)]
    exact (integrable_const (1:ℝ)).mono' hFM.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (hBf x).1];exact (hBf x).2)
  have hExact : J=∫ y in (0:ℝ)..φ W,f y := by
    have H := effective_shared_mark_conditional_arm_probability j (fun _=>clockMeasure) ν t s
    change J=_ at H
    rw [H]
    simp_rw [(effective_shared_conditional_arm_mass_chart j ν t s _).1,
      (effective_shared_conditional_arm_mass_chart j ν t s _).2]
    unfold effectiveSharedCenterWeight clockMeasure
    rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    calc
      _ = ∫ y in (0:ℝ)..1,if y<φ W then f y else 0 := by
        apply intervalIntegral.integral_congr
        intro y _
        simp only [hMin,lt_min_iff]
        split <;> simp [f,P,Q,wL,wR, *]
      _ = _ := effective_proxy_tetra_strict_mark_clip f hB
  let C := fun x=>P*Q*((κ^2)^(j.val+j.rev.val)*κ/D^L)*
    (Real.exp x*effectiveFactorialLengthWeight (U-x) (V-x) (j.val,j.rev.val))
  have hC : Continuous C := by unfold C effectiveFactorialLengthWeight; fun_prop
  rw [hExact]
  refine (le_abs_self _).trans (effective_proxy_phase_integral_majorant hD hW hB.2 f C hFI hC ?_)
  intro x hx
  have htx : φ x≤t := hφ.monotone (hx.2.trans (min_le_left _ _))
  have hLU := effective_proxy_uniform_arm_dominated j.val hD hx.1 (hx.2.trans (min_le_left _ _))
    ht wL hLMeas hLB
    (fun i y hy=>effective_proxy_life_two_step_majorant _ _
      (hQ _ y ⟨(hφ0 ▸ hφ.monotone hx.1).trans hy.1,hy.2.trans ht⟩)
      (hQ _ y ⟨(hφ0 ▸ hφ.monotone hx.1).trans hy.1,hy.2.trans ht⟩))
  have hRU := effective_proxy_uniform_arm_dominated j.rev.val hD hx.1 (hx.2.trans (min_le_right _ _))
    hs wR hRMeas hRB
    (fun i y hy=>effective_proxy_life_two_step_majorant _ _
      (hQ _ y ⟨(hφ0 ▸ hφ.monotone hx.1).trans hy.1,hy.2.trans hs⟩)
      (hQ _ y ⟨(hφ0 ▸ hφ.monotone hx.1).trans hy.1,hy.2.trans hs⟩))
  have hr := hQ (.inr j) (φ x) ⟨hφ0 ▸ hφ.monotone hx.1,htx.trans ht⟩
  rw [show effectiveProxySafeProfile D (φ x)=Real.exp (-x) from effective_proxy_safe_profile_phase hD hx.1] at hr
  rw [abs_of_nonneg (hBf _).1]
  have hCtr := effective_proxy_shared_face_center_upper hD (effective_lifetime_tail_bounds (ν (.inr j)) (φ x)).1 hr
    (H:=1) (by norm_num)
  rw [mul_one,abs_of_nonneg (mul_nonneg (show 0≤Real.exp (2*x)/D by positivity)
    (effective_lifetime_tail_bounds (ν (.inr j)) (φ x)).1)] at hCtr
  let LEFT := (κ^2)^j.val*((U-x)^j.val/((j.val.factorial:ℝ)*D^j.val))
  let RIGHT := (κ^2)^j.rev.val*((V-x)^j.rev.val/((j.rev.val.factorial:ℝ)*D^j.rev.val))
  have hL0 : 0≤LEFT := hLU.1.trans hLU.2
  have Hmul := mul_le_mul (mul_le_mul hCtr hLU.2 hLU.1 (by positivity)) hRU.2 hRU.1
    (mul_nonneg (by positivity) hL0)
  have hPQ : 0≤P*Q := mul_nonneg hP.1 hQ'.1
  refine (show f (φ x)*(Real.exp (2*x)/D) =
    (P*Q)*(((Real.exp (2*x)/D)*offLifetimeTail (ν (.inr j)) (φ x))*
      effectiveUniformArmMass wL (φ x) t*effectiveUniformArmMass wR (φ x) s) by unfold f; ring).le.trans ?_
  refine (mul_le_mul_of_nonneg_left Hmul hPQ).trans_eq ?_
  have hLen : j.val+j.rev.val+1=L := by rw [Fin.val_rev];omega
  unfold C effectiveFactorialLengthWeight
  rw [←congrArg (fun m : ℕ=>D^m) hLen,pow_succ D (j.val+j.rev.val),pow_add D, pow_add (κ^2)]
  have hJ : (j.val.factorial:ℝ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero j.val)
  have hK : (j.rev.val.factorial:ℝ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero j.rev.val)
  field_simp [hD.ne',hJ,hK]

#print axioms effective_proxy_path_shared_mark_positive
end
end JSP960.TrueFourCycle
