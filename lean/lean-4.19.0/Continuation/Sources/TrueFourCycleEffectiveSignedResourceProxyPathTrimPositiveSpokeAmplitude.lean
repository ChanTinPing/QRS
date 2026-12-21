module

public import TrueFourCycleEffectiveSignedResourceProxyPathRepeatCentralBudget
public import TrueFourCycleEffectiveSignedResourceProxyPathTrimPositiveSpokeKernel
public import TrueFourCycleEffectiveSignedResourceProxyPathOpenSpokePointwise
public import TrueFourCycleEffectiveSignedResourceProxyPathPhaseRectangleBounded
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral JSP960.BookPrivateCavity
open scoped Interval Classical
noncomputable section

set_option maxHeartbeats 5500000 in
/-- Joint spoke probe with the central deficit removed, but all
actual clock cuts and both port horizons retained. -/
theorem effective_proxy_trim_positive_spoke_phase {L p q : ℕ} (h : p+1+(q+1)=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    {D U V κ : ℝ} (hD : 0<D) (hU : 0≤U) (hV : 0≤V) (hκ : 0≤κ)
    (ht : effectiveLinkPhysicalTime D U≤1) (hs : effectiveLinkPhysicalTime D V≤1)
    (hQ : ∀ e,∀ t∈Set.Icc (0:ℝ) 1,offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    effectiveProxyProbeProbability (fun _=>clockMeasure) ν (p+1) (q+1) t s ≤
      ∫ x in (0:ℝ)..U,∫ y in (0:ℝ)..V,
        (offLifetimeTail (ν (.inl 0)) t*offLifetimeTail (ν (.inl (Fin.last L))) s)*
        ((κ^2)^(p+q)*κ^3/D^L)*
        (Real.exp (min x y)*effectiveFactorialLengthWeight (U-x) (V-y) (p,q)) := by
  intro t s
  let φ := effectiveLinkPhysicalTime D
  let F := effectiveProxyTrimPositiveSpokeKernel h ν t s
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
  rw [effective_proxy_trim_positive_spoke_kernel_exact h ν ht' hs']
  obtain ⟨hM,hB⟩:=effective_proxy_trim_positive_spoke_kernel_measured h ν t s
  obtain ⟨hI,hO⟩:=effective_proxy_bounded_integrable_rectangle F hM ht'.1 hs'.1
    (C:=1) (fun a b=>by rw [abs_of_nonneg (hB a b).1];exact (hB a b).2)
  have hGC : Continuous (Function.uncurry G) := by
    unfold Function.uncurry G effectiveFactorialLengthWeight
    fun_prop
  refine (le_abs_self _).trans (effective_proxy_phase_rectangle_continuous_majorant hD hU hV ht hs F G hI hO hGC ?_)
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
    (show (0:ℝ)≤0 ∧ (0:ℝ)≤1 by norm_num)
    HL.1 HR.1 HL.2 HR.2
  simpa only [F,effectiveProxyTrimPositiveSpokeKernel,G,h,sub_zero,mul_one] using E

set_option maxHeartbeats 6500000 in
/-- Uniform fixed-word positive spoke bill for replacing the local
banned product by the common heterogeneous law. -/
theorem effective_proxy_trim_positive_spoke_word_amplitude
    {L p q : ℕ} (h : p+1+(q+1)=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)]
    {D U V κ : ℝ} (hD : 0<D) (hU : 0≤U) (hV : 0≤V)
    (hκ : 1≤κ) (hκL : κ^(2*L+1:ℕ)≤2)
    (ht : effectiveLinkPhysicalTime D U∈Icc (0:ℝ) 1)
    (hs : effectiveLinkPhysicalTime D V∈Icc (0:ℝ) 1)
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let μ := fun _ : Fin L=>clockMeasure
    effectiveProxyProbeProbability μ ν (p+1) (q+1)
        (effectiveLinkPhysicalTime D U) (effectiveLinkPhysicalTime D V) ≤
      (2*Real.exp (-(U+V))*effectiveProxyRepeatSpokePhaseCost p q U V)*(D⁻¹)^L := by
  intro μ
  let t := effectiveLinkPhysicalTime D U
  let s := effectiveLinkPhysicalTime D V
  let P := offLifetimeTail (ν (.inl 0)) t
  let Q := offLifetimeTail (ν (.inl (Fin.last L))) s
  let X := effectiveProxyRepeatSpokePhaseCost p q U V
  have hP : P≤κ*Real.exp (-U) := by
    have H := hQ (.inl 0) t ht
    rw [effective_proxy_safe_profile_phase hD hU] at H
    exact H
  have hS : Q≤κ*Real.exp (-V) := by
    have H := hQ (.inl (Fin.last L)) s hs
    rw [effective_proxy_safe_profile_phase hD hV] at H
    exact H
  have h₁ : P*Q≤κ^2*Real.exp (-(U+V)) := by
    refine (mul_le_mul hP hS ENNReal.toReal_nonneg (by positivity)).trans_eq ?_
    rw [show -(U+V)=-U + -V by ring,Real.exp_add]
    ring
  have hB := effective_proxy_trim_positive_spoke_phase h ν hD hU hV (zero_le_one.trans hκ) ht.2 hs.2 hQ
  simp_rw [intervalIntegral.integral_const_mul] at hB
  refine hB.trans ?_
  change (P*Q)*((κ^2)^(p+q)*κ^3/D^L)*X≤_
  rw [div_eq_mul_inv,←inv_pow]
  have hC' : κ^2*((κ^2)^(p+q)*κ^3)≤2 := by
    calc
      _ = κ^(2*L+1:ℕ) := by
        rw [←pow_mul,←pow_add,←pow_add]
        congr 1
        omega
      _ ≤ _ := hκL
  have hX : 0≤X := effective_proxy_repeat_spoke_phase_cost_nonneg p q hU hV
  calc
    _ ≤ (κ^2*Real.exp (-(U+V)))*(((κ^2)^(p+q)*κ^3)*(D⁻¹)^L)*X :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₁ (by positivity)) hX
    _ = (κ^2*((κ^2)^(p+q)*κ^3))*(Real.exp (-(U+V))*X*(D⁻¹)^L) := by ring
    _ ≤ 2*(Real.exp (-(U+V))*X*(D⁻¹)^L) := mul_le_mul_of_nonneg_right hC' (by positivity)
    _ = _ := by ring

#print axioms effective_proxy_trim_positive_spoke_word_amplitude
end
end JSP960.TrueFourCycle
