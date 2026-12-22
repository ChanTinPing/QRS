module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundarySpokePacket
public import TrueFourCycleEffectiveSignedResourceProxyPathPositiveBoundaryClock
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral JSP960.BookPrivateCavity
open scoped Interval Classical
noncomputable section

set_option maxHeartbeats 3600000 in
/-- An empty arm imposes its fixed endpoint deadline on the shared
spoke. Use covariance ≤ that endpoint's survival, without dividing
by a small survival or introducing a second named mark. -/
theorem effective_proxy_boundary_joint_positive {k : ℕ}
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
    let A := fun a=>offLifetimeTail m (max a s)*offLifetimeTail r a*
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
    have hmax : Measurable (fun a : ℝ => offLifetimeTail m (max a s)) :=
      hm.comp ((continuous_id.max (continuous_const (y:=s))).measurable)
    unfold A
    exact (hmax.mul
      (effective_offLifetimeTail_measurable r)).mul
      (measurable_const.mul (effective_proxy_uniform_arm_param_measurable w hW t))
  have hJoint (a : ℝ) : 0≤offLifetimeTail m (max a s) ∧
      offLifetimeTail m (max a s)≤offLifetimeTail m a ∧
      offLifetimeTail m (max a s)≤offLifetimeTail m s := by
    have hMono : Antitone (offLifetimeTail m) := by
      intro x y hxy
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ioi_subset_Ioi hxy))
    exact ⟨(effective_lifetime_tail_bounds m _).1,
      hMono (le_max_left _ _),hMono (le_max_right _ _)⟩
  have ha (a : ℝ) : 0≤A a ∧ A a≤1 := by
    have H := hJoint a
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
  have hC := hJoint (φ x)
  have hr := hR (φ x) hxt
  rw [effective_proxy_safe_profile_phase hD hx.1] at hr
  have H := effective_proxy_uniform_arm_dominated k hD hx.1 hx.2 ht w hW hB
    (fun i a ha=>hQ i a ⟨hxt.1.trans ha.1,ha.2⟩)
  rw [abs_of_nonneg (ha _).1]
  have hRR := effective_lifetime_tail_bounds r (φ x)
  have M := effective_lifetime_tail_bounds m s
  have HB := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul hC.2.2 hr hRR.1 M.1)
      (mul_le_mul_of_nonneg_left H.2 hP.1) (mul_nonneg hP.1 H.1)
      (mul_nonneg M.1 (mul_nonneg hκ (Real.exp_pos _).le)))
    (by positivity : 0 ≤ Real.exp (2*x)/D)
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

set_option maxHeartbeats 4000000 in
theorem effective_proxy_path_right_empty_joint_positive {p : ℕ}
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    {D U V κ : ℝ} (hD : 0<D) (hU : 0≤U) (_hV : 0≤V) (hκ : 0≤κ)
    (ht : effectiveLinkPhysicalTime D U≤1) (_hs : effectiveLinkPhysicalTime D V≤1)
    (hQ : ∀ e,∀ t∈Icc (0:ℝ) 1,offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    |∫ w,effectiveJointMarkWeight ν (p+1) 0 t s w ∂
      Measure.pi (fun _ : Fin (p+1)=>clockMeasure)| ≤
      ∫ x in (0:ℝ)..U,
        (offLifetimeTail (ν (.inl 0)) t*offLifetimeTail (ν (.inl (Fin.last (p+1)))) s)*
        ((κ^2)^p*κ/D^(p+1))*(Real.exp x*((U-x)^p/(p.factorial:ℝ))) := by
  intro t s
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hφ0 (x : ℝ) (hx : 0≤x) : 0≤effectiveLinkPhysicalTime D x := by
    unfold effectiveLinkPhysicalTime
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith))) (by positivity)
  have hcut : t∈Icc (0:ℝ) 1 := ⟨hφ0 _ hU,ht⟩
  let w := effectiveSpokeLeftStep (show p≤p+1 by omega) ν
  let A := fun a=>offLifetimeTail (ν (.inl (Fin.last (p+1)))) (max a s)*
    offLifetimeTail (ν (.inr (Fin.last p))) a*(offLifetimeTail (ν (.inl 0)) t*
      effectiveUniformArmMass w a t)
  have hExact : (∫ z,effectiveJointMarkWeight ν (p+1) 0 t s z ∂
      Measure.pi (fun _ : Fin (p+1)=>clockMeasure)) =
      ∫ a in (0:ℝ)..t,A a := by
    rw [effective_proxy_empty_right_joint_conditional_integral (fun _=>clockMeasure) ν t s]
    unfold clockMeasure
    rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    calc
      _ = ∫ a in (0:ℝ)..1,if a<t then A a else 0 := by
        apply intervalIntegral.integral_congr
        intro a _
        have hArm := effective_spoke_ordinary_arm_mass
          (p:=p) (q:=0) (by omega) (by omega) ν t s a a
        dsimp only
        unfold clockMeasure at hArm
        rw [hArm.1]
        by_cases ha : a<t
        · simp only [effectiveProxyRightEmptyJointCenter,ite_eq_left ha,A,w]
        · simp [effectiveProxyRightEmptyJointCenter,ha]
      _ = _ := effective_proxy_tetra_strict_mark_clip A hcut
  rw [hExact]
  exact effective_proxy_boundary_joint_positive (ν (.inl (Fin.last (p+1)))) (ν (.inr (Fin.last p))) w
    (fun _=>(effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _))
    (effective_proxy_left_step_unit (by omega) ν)
    hD hU hκ (effective_lifetime_tail_bounds (ν (.inl 0)) t) ht
    (fun a ha=>hQ _ a ⟨ha.1,ha.2.trans ht⟩)
    (fun _ a ha=>effective_proxy_life_two_step_majorant _ _
      (hQ _ a ⟨ha.1,ha.2.trans ht⟩)
      (hQ _ a ⟨ha.1,ha.2.trans ht⟩))

#print axioms effective_proxy_path_right_empty_joint_positive

set_option maxHeartbeats 4000000 in
theorem effective_proxy_path_left_empty_joint_positive {p : ℕ}
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    {D U V κ : ℝ} (hD : 0<D) (_hU : 0≤U) (hV : 0≤V) (hκ : 0≤κ)
    (_ht : effectiveLinkPhysicalTime D U≤1) (hs : effectiveLinkPhysicalTime D V≤1)
    (hQ : ∀ e,∀ t∈Icc (0:ℝ) 1,offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    |∫ w,effectiveJointMarkWeight ν 0 (p+1) t s w ∂
      Measure.pi (fun _ : Fin (p+1)=>clockMeasure)| ≤
      ∫ x in (0:ℝ)..V,
        (offLifetimeTail (ν (.inl (Fin.last (p+1)))) s*offLifetimeTail (ν (.inl 0)) t)*
        ((κ^2)^p*κ/D^(p+1))*(Real.exp x*((V-x)^p/(p.factorial:ℝ))) := by
  intro t s
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hφ0 (x : ℝ) (hx : 0≤x) : 0≤effectiveLinkPhysicalTime D x := by
    unfold effectiveLinkPhysicalTime
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith))) (by positivity)
  have hcut : s∈Icc (0:ℝ) 1 := ⟨hφ0 _ hV,hs⟩
  let w := effectiveSpokeRightStep (show p≤p+1 by omega) ν
  let A := fun a=>offLifetimeTail (ν (.inl 0)) (max a t)*
    offLifetimeTail (ν (.inr 0)) a*(offLifetimeTail (ν (.inl (Fin.last (p+1)))) s*
      effectiveUniformArmMass w a s)
  have hExact : (∫ z,effectiveJointMarkWeight ν 0 (p+1) t s z ∂
      Measure.pi (fun _ : Fin (p+1)=>clockMeasure)) =
      ∫ a in (0:ℝ)..s,A a := by
    rw [effective_proxy_empty_left_joint_conditional_integral (fun _=>clockMeasure) ν t s]
    unfold clockMeasure
    rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    calc
      _ = ∫ a in (0:ℝ)..1,if a<s then A a else 0 := by
        apply intervalIntegral.integral_congr
        intro a _
        have hArm := effective_spoke_ordinary_arm_mass
          (p:=0) (q:=p) (by omega) (by omega) ν t s a a
        dsimp only
        unfold clockMeasure at hArm
        rw [hArm.2]
        by_cases ha : a<s
        · simp only [effectiveProxyLeftEmptyJointCenter,ite_eq_left ha,A,w]
          have hm : offLifetimeTail (ν (.inl 0)) (max t a) =
              offLifetimeTail (ν (.inl 0)) (max a t) := by
            rw [max_comm]
          rw [hm]
        · simp [effectiveProxyLeftEmptyJointCenter,ha]
      _ = _ := effective_proxy_tetra_strict_mark_clip A hcut
  rw [hExact]
  exact effective_proxy_boundary_joint_positive (ν (.inl 0)) (ν (.inr 0)) w
    (fun _=>(effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _))
    (effective_proxy_right_step_unit (by omega) ν)
    hD hV hκ (effective_lifetime_tail_bounds (ν (.inl (Fin.last (p+1)))) s) hs
    (fun a ha=>hQ _ a ⟨ha.1,ha.2.trans hs⟩)
    (fun _ a ha=>effective_proxy_life_two_step_majorant _ _
      (hQ _ a ⟨ha.1,ha.2.trans hs⟩)
      (hQ _ a ⟨ha.1,ha.2.trans hs⟩))

#print axioms effective_proxy_path_left_empty_joint_positive
end
end JSP960.TrueFourCycle
