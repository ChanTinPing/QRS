module

public import TrueFourCycleEffectiveSignedResourceProxyPathArmParamMeasurable
public import TrueFourCycleEffectiveSignedResourceProxyPathStrictRectangle
public import TrueFourCycleEffectiveSharedSpokeConditionalIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset intervalIntegral JSP960.BookPrivateCavity
open scoped BigOperators Interval Classical
noncomputable section

/-- Two independent central marks and their three distinct resource
tails, before the time cut is applied. Carry the actual heterogeneous
endpoint factors; the single shared port contributes a covariance. -/
def effectiveProxyOpenSpokeKernel {L p q : ℕ} (h : p+1+(q+1)=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) (t s a b : ℝ) : ℝ :=
  let m := offLifetimeTail (ν (.inl ⟨p+1,by omega⟩))
  let A := offLifetimeTail (ν (.inr ⟨p,by omega⟩))
  let B := offLifetimeTail (ν (.inr ⟨p+1,by omega⟩))
  m (max a b)*(1-m (min a b))*A a*B b *
    (offLifetimeTail (ν (.inl 0)) t *
      effectiveUniformArmMass (effectiveSpokeLeftStep (show p≤L by omega) ν) a t) *
    (offLifetimeTail (ν (.inl (Fin.last L))) s *
      effectiveUniformArmMass (effectiveSpokeRightStep (show q≤L by omega) ν) b s)

set_option maxHeartbeats 3500000 in
theorem effective_proxy_open_spoke_kernel_exact {L p q : ℕ} (h : p+1+(q+1)=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    {t s : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) :
    (∫ w,effectiveVertexMeetingMarkKernel h ν t s w ∂
      Measure.pi (fun _ : Fin L=>clockMeasure)) =
      ∫ a in (0:ℝ)..t,∫ b in (0:ℝ)..s,effectiveProxyOpenSpokeKernel h ν t s a b := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  rw [effective_interior_spoke_conditional_arm_integral h (fun _=>clockMeasure) ν t s]
  dsimp only
  rw [←effective_proxy_strict_clock_rectangle (effectiveProxyOpenSpokeKernel h ν t s) ht hs]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with a
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with b
  obtain ⟨hL,hR⟩:=effective_spoke_ordinary_arm_mass (L:=L)
    (p:=p) (q:=q) (by omega) (by omega) ν t s a b
  rw [hL,hR]
  by_cases H : a<t ∧ b<s
  · simp only [effectiveSpokeCenter,effectiveProxyOpenSpokeKernel,ite_eq_left H]
  · simp only [effectiveSpokeCenter,ite_eq_right H,zero_mul]

#print axioms effective_proxy_open_spoke_kernel_exact
end
end JSP960.TrueFourCycle
