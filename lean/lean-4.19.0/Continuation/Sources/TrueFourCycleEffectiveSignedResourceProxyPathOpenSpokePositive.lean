module

public import TrueFourCycleEffectiveSignedResourceProxyPathOpenSpokeMeasured
public import TrueFourCycleEffectiveSignedResourceProxyPathOpenSpokePointwise
public import TrueFourCycleEffectiveSignedResourceProxyPathPhaseRectangleBounded
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral JSP960.BookPrivateCavity
open scoped Interval Classical
noncomputable section

set_option maxHeartbeats 5500000 in
/-- Literal interior one-shared-spoke sector; two central marks, both
ordinary-arm factorials and each root charged once. Short and long
labels are untouched: this pays a fixed path before roster summing. -/
theorem effective_proxy_path_open_spoke_positive {L p q : ℕ} (h : p+1+(q+1)=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    {D U V κ : ℝ} (hD : 0<D) (hU : 0≤U) (hV : 0≤V) (hκ : 0≤κ)
    (ht : effectiveLinkPhysicalTime D U≤1) (hs : effectiveLinkPhysicalTime D V≤1)
    (hQ : ∀ e,∀ t∈Set.Icc (0:ℝ) 1,offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    |∫ w,effectiveVertexMeetingMarkKernel h ν t s w ∂
      Measure.pi (fun _ : Fin L=>clockMeasure)| ≤
      ∫ x in (0:ℝ)..U,∫ y in (0:ℝ)..V,
        (offLifetimeTail (ν (.inl 0)) t*offLifetimeTail (ν (.inl (Fin.last L))) s)*
        ((κ^2)^(p+q)*κ^3/D^L)*
        (Real.exp (min x y)*effectiveFactorialLengthWeight (U-x) (V-y) (p,q)) := by
  intro t s
  let φ := effectiveLinkPhysicalTime D
  let F := effectiveProxyOpenSpokeKernel h ν t s
  let P := offLifetimeTail (ν (.inl 0)) t
  let Q := offLifetimeTail (ν (.inl (Fin.last L))) s
  let G := fun x y=>(P*Q)*((κ^2)^(p+q)*κ^3/D^L)*
    (Real.exp (min x y)*effectiveFactorialLengthWeight (U-x) (V-y) (p,q))
  have hφ : Monotone φ := by
    intro a b hab
    unfold φ effectiveLinkPhysicalTime
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) 1) (by positivity)
  have hφ0 : φ 0=0 := by simp [φ,effectiveLinkPhysicalTime]
  have hPos (x : ℝ) (hx : 0≤x) : 0≤φ x := hφ0 ▸ hφ hx
  have ht' : t∈Icc (0:ℝ) 1 := ⟨hPos _ hU,ht⟩
  have hs' : s∈Icc (0:ℝ) 1 := ⟨hPos _ hV,hs⟩
  rw [effective_proxy_open_spoke_kernel_exact h ν ht' hs']
  obtain ⟨hM,hB⟩:=effective_proxy_open_spoke_kernel_measured h ν t s
  obtain ⟨hI,hO⟩:=effective_proxy_bounded_integrable_rectangle F hM ht'.1 hs'.1
    (C:=1) (fun a b=>by rw [abs_of_nonneg (hB a b).1];exact (hB a b).2)
  have hGC : Continuous (Function.uncurry G) := by
    unfold Function.uncurry G effectiveFactorialLengthWeight
    fun_prop
  apply effective_proxy_phase_rectangle_continuous_majorant hD hU hV ht hs F G hI hO hGC
  intro x hx y hy
  have hx' : φ x∈Icc (0:ℝ) 1 := ⟨hPos _ hx.1,(hφ hx.2).trans ht⟩
  have hy' : φ y∈Icc (0:ℝ) 1 := ⟨hPos _ hy.1,(hφ hy.2).trans hs⟩
  have hmax : max (φ x) (φ y)=φ (max x y) := by
    rcases le_total x y with H|H
    · rw [max_eq_right H,max_eq_right (hφ H)]
    · rw [max_eq_left H,max_eq_left (hφ H)]
  have hctr := hQ (.inl ⟨p+1,by omega⟩) (max (φ x) (φ y))
    ⟨le_max_of_le_left hx'.1,max_le hx'.2 hy'.2⟩
  have hleft := hQ (.inr ⟨p,by omega⟩) (φ x) hx'
  have hright := hQ (.inr ⟨p+1,by omega⟩) (φ y) hy'
  have hBandMax := effective_proxy_safe_profile_phase hD (le_max_of_le_left hx.1 : 0 ≤ max x y)
  have hxMax : effectiveProxySafeProfile D (max (φ x) (φ y))=Real.exp (-(max x y)) := by
    rw [hmax]
    exact hBandMax
  rw [hxMax] at hctr
  rw [effective_proxy_safe_profile_phase hD hx.1] at hleft
  rw [effective_proxy_safe_profile_phase hD hy.1] at hright
  let Lw := effectiveSpokeLeftStep (show p≤L by omega) ν
  let Rw := effectiveSpokeRightStep (show q≤L by omega) ν
  have HL := effective_proxy_uniform_arm_dominated p hD hx.1 hx.2 ht Lw
    (fun i=>(effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _))
    (effective_proxy_left_step_unit (by omega) ν)
    (fun _ z hz=>effective_proxy_life_two_step_majorant _ _
      (hQ _ z ⟨hx'.1.trans hz.1,hz.2.trans ht⟩)
      (hQ _ z ⟨hx'.1.trans hz.1,hz.2.trans ht⟩))
  have HR := effective_proxy_uniform_arm_dominated q hD hy.1 hy.2 hs Rw
    (fun i=>(effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _))
    (effective_proxy_right_step_unit (by omega) ν)
    (fun _ z hz=>effective_proxy_life_two_step_majorant _ _
      (hQ _ z ⟨hy'.1.trans hz.1,hz.2.trans hs⟩)
      (hQ _ z ⟨hy'.1.trans hz.1,hz.2.trans hs⟩))
  have E := effective_proxy_open_spoke_pointwise hD hκ
    (effective_lifetime_tail_bounds (ν (.inl 0)) t).1
    (effective_lifetime_tail_bounds (ν (.inl (Fin.last L))) s).1
    (effective_lifetime_tail_bounds (ν (.inr ⟨p,by omega⟩)) (φ x)).1
    (effective_lifetime_tail_bounds (ν (.inr ⟨p+1,by omega⟩)) (φ y)).1
    (effective_lifetime_tail_bounds (ν (.inl ⟨p+1,by omega⟩)) (max (φ x) (φ y))).1
    hleft hright hctr
    (effective_lifetime_tail_bounds (ν (.inl ⟨p+1,by omega⟩)) (min (φ x) (φ y)))
    HL.1 HR.1 HL.2 HR.2
  simpa only [F,effectiveProxyOpenSpokeKernel,G,h] using E

#print axioms effective_proxy_path_open_spoke_positive
end
end JSP960.TrueFourCycle
