module

public import TrueFourCycleEffectiveSignedResourceProxyPathOpenSpokeMeasured
public import TrueFourCycleEffectiveSignedResourceProxyPathPositiveJointClock
public import TrueFourCycleEffectiveSignedResourceProxyPathMainProbeRebase
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset intervalIntegral JSP960.BookPrivateCavity
open scoped BigOperators Interval Classical
noncomputable section

def effectiveProxyTrimPositiveSpokeKernel {L p q : ℕ} (h : p+1+(q+1)=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) (t s a b : ℝ) : ℝ :=
  let m := offLifetimeTail (ν (.inl ⟨p+1,by omega⟩))
  let A := offLifetimeTail (ν (.inr ⟨p,by omega⟩))
  let B := offLifetimeTail (ν (.inr ⟨p+1,by omega⟩))
  m (max a b)*A a*B b *
    (offLifetimeTail (ν (.inl 0)) t *
      effectiveUniformArmMass (effectiveSpokeLeftStep (show p≤L by omega) ν) a t) *
    (offLifetimeTail (ν (.inl (Fin.last L))) s *
      effectiveUniformArmMass (effectiveSpokeRightStep (show q≤L by omega) ν) b s)

theorem effective_proxy_trim_positive_spoke_kernel_measured {L p q : ℕ} (h : p+1+(q+1)=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)] (t s : ℝ) :
    Measurable (Function.uncurry (effectiveProxyTrimPositiveSpokeKernel h ν t s)) ∧
      ∀ a b,effectiveProxyTrimPositiveSpokeKernel h ν t s a b∈Icc (0:ℝ) 1 := by
  have hL (i : Fin p) : Measurable (effectiveSpokeLeftStep (show p≤L by omega) ν i) :=
    (effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _)
  have hR (i : Fin q) : Measurable (effectiveSpokeRightStep (show q≤L by omega) ν i) :=
    (effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _)
  constructor
  · unfold Function.uncurry effectiveProxyTrimPositiveSpokeKernel
    dsimp only
    let m := offLifetimeTail (ν (.inl ⟨p+1,by omega⟩))
    have hm : Measurable m := effective_offLifetimeTail_measurable _
    have hmax := hm.comp ((continuous_fst.max continuous_snd).measurable)
    have hA := (effective_offLifetimeTail_measurable (ν (.inr ⟨p,by omega⟩))).comp (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
    have hB := (effective_offLifetimeTail_measurable (ν (.inr ⟨p+1,by omega⟩))).comp (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
    have hML := (effective_proxy_uniform_arm_param_measurable _ hL t).comp (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
    have hMR := (effective_proxy_uniform_arm_param_measurable _ hR s).comp (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
    exact ((hmax.mul hA).mul hB).mul
      (measurable_const.mul hML) |>.mul (measurable_const.mul hMR)
  · intro a b
    let m := offLifetimeTail (ν (.inl ⟨p+1,by omega⟩))
    have ht := effective_lifetime_tail_bounds (ν (.inl 0)) t
    have hs := effective_lifetime_tail_bounds (ν (.inl (Fin.last L))) s
    have hM := effective_lifetime_tail_bounds (ν (.inl ⟨p+1,by omega⟩)) (max a b)
    have hA := effective_lifetime_tail_bounds (ν (.inr ⟨p,by omega⟩)) a
    have hB := effective_lifetime_tail_bounds (ν (.inr ⟨p+1,by omega⟩)) b
    have hUL := effective_proxy_uniform_arm_unit _ hL
      (effective_proxy_left_step_unit (by omega) ν) a t
    have hUR := effective_proxy_uniform_arm_unit _ hR
      (effective_proxy_right_step_unit (by omega) ν) b s
    unfold effectiveProxyTrimPositiveSpokeKernel
    exact effective_proxy_product_unit
      (effective_proxy_product_unit
        (effective_proxy_product_unit (effective_proxy_product_unit hM hA) hB)
        (effective_proxy_product_unit ht hUL))
      (effective_proxy_product_unit hs hUR)

set_option maxHeartbeats 3500000 in
theorem effective_proxy_trim_positive_spoke_kernel_exact {L p q : ℕ} (h : p+1+(q+1)=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    {t s : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) :
    effectiveProxyProbeProbability (fun _=>clockMeasure) ν (p+1) (q+1) t s =
      ∫ a in (0:ℝ)..t,∫ b in (0:ℝ)..s,effectiveProxyTrimPositiveSpokeKernel h ν t s a b := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  unfold effectiveProxyProbeProbability
  rw [effective_probe_joint_probability_integral (p+1) (q+1)]
  rw [effective_proxy_joint_spoke_conditional_arm_integral h (fun _=>clockMeasure) ν t s]
  dsimp only
  rw [←effective_proxy_strict_clock_rectangle (effectiveProxyTrimPositiveSpokeKernel h ν t s) ht hs]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with a
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with b
  obtain ⟨hL,hR⟩:=effective_spoke_ordinary_arm_mass (L:=L)
    (p:=p) (q:=q) (by omega) (by omega) ν t s a b
  rw [hL,hR]
  by_cases H : a<t ∧ b<s
  · simp only [effectiveProxyJointSpokePhysicalCenter,effectiveProxyTrimPositiveSpokeKernel,ite_eq_left H]
  · simp only [effectiveProxyJointSpokePhysicalCenter,ite_eq_right H,zero_mul]

#print axioms effective_proxy_trim_positive_spoke_kernel_exact
end
end JSP960.TrueFourCycle
