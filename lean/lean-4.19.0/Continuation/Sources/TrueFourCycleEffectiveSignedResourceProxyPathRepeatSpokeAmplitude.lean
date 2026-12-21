module

public import TrueFourCycleEffectiveSignedResourceProxyPathOpenSpokePositive
public import TrueFourCycleEffectiveSignedResourceProxyPathMissingRimProbes
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical BigOperators Interval
noncomputable section

def effectiveProxyRepeatSpokePhaseCost (p q : ℕ) (U V : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..U,∫ y in (0:ℝ)..V,
    Real.exp (min x y)*effectiveFactorialLengthWeight (U-x) (V-y) (p,q)

theorem effective_proxy_repeat_spoke_phase_cost_nonneg
    (p q : ℕ) {U V : ℝ} (hU : 0≤U) (hV : 0≤V) :
    0≤effectiveProxyRepeatSpokePhaseCost p q U V := by
  unfold effectiveProxyRepeatSpokePhaseCost
  apply intervalIntegral.integral_nonneg hU
  intro x hx
  apply intervalIntegral.integral_nonneg hV
  intro y hy
  have h₁ : 0≤U-x := sub_nonneg.mpr hx.2
  have h₂ : 0≤V-y := sub_nonneg.mpr hy.2
  unfold effectiveFactorialLengthWeight
  positivity

set_option maxHeartbeats 6500000 in
/-- Fixed word, two physical center clocks. Restore the endpoint
tails using the same profile band and charge only one near-unit
factor per tested lifetime. This is the right amplitude for the
bare repeat mask, not the coarser extra-chord amplitude. -/
theorem effective_proxy_repeat_spoke_word_amplitude
    {L p q : ℕ} (h : p+1+(q+1)=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)]
    {D U V κ : ℝ} (hD : 0<D) (hU : 0≤U) (hV : 0≤V)
    (hκ : 1≤κ) (hκL : κ^(2*L+1:ℕ)≤2)
    (ht : effectiveLinkPhysicalTime D U∈Icc (0:ℝ) 1)
    (hs : effectiveLinkPhysicalTime D V∈Icc (0:ℝ) 1)
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let μ := fun _ : Fin L=>clockMeasure
    |∫ w,effectiveVertexMeetingMarkKernel h ν
        (effectiveLinkPhysicalTime D U) (effectiveLinkPhysicalTime D V) w ∂Measure.pi μ| ≤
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
  have hB := effective_proxy_path_open_spoke_positive h ν hD hU hV (zero_le_one.trans hκ) ht.2 hs.2 hQ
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

#print axioms effective_proxy_repeat_spoke_word_amplitude
end
end JSP960.TrueFourCycle
