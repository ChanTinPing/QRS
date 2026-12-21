module

public import TrueFourCycleEffectiveSignedResourceProxyPathRepeatSpokeAmplitude
public import TrueFourCycleEffectiveSignedResourceProxyPathSharedMarkPositive
public import TrueFourCycleEffectiveSignedResourceProxyPathFullProbeRebase
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical BigOperators Interval
noncomputable section

def effectiveProxyRepeatFacePhaseCost (p q : ℕ) (U V : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..min U V,
    Real.exp x*effectiveFactorialLengthWeight (U-x) (V-x) (p,q)

theorem effective_proxy_repeat_face_phase_cost_nonneg
    (p q : ℕ) {U V : ℝ} (hU : 0≤U) (hV : 0≤V) :
    0≤effectiveProxyRepeatFacePhaseCost p q U V := by
  unfold effectiveProxyRepeatFacePhaseCost
  apply intervalIntegral.integral_nonneg (le_min hU hV)
  intro x hx
  have h₁ : 0≤U-x := sub_nonneg.mpr (hx.2.trans (min_le_left _ _))
  have h₂ : 0≤V-x := sub_nonneg.mpr (hx.2.trans (min_le_right _ _))
  unfold effectiveFactorialLengthWeight
  positivity

set_option maxHeartbeats 6500000 in
/-- Fixed word, one shared face clock; the normalization keeps the
same near-unit power as the two-clock spoke. -/
theorem effective_proxy_repeat_face_word_amplitude
    {L : ℕ} (j : Fin L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    {D U V κ : ℝ} (hD : 0<D) (hU : 0≤U) (hV : 0≤V)
    (hκ : 1≤κ) (hκL : κ^(2*L+1:ℕ)≤2)
    (ht : effectiveLinkPhysicalTime D U∈Icc (0:ℝ) 1)
    (hs : effectiveLinkPhysicalTime D V∈Icc (0:ℝ) 1)
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let μ := fun _ : Fin L=>clockMeasure
    (effectiveProxyProbeProbability μ ν (j.val+1) (j.rev.val+1)
      (effectiveLinkPhysicalTime D U) (effectiveLinkPhysicalTime D V)) ≤
      (2*Real.exp (-(U+V))*effectiveProxyRepeatFacePhaseCost j.val j.rev.val U V)*(D⁻¹)^L := by
  intro μ
  let t := effectiveLinkPhysicalTime D U
  let s := effectiveLinkPhysicalTime D V
  let P := offLifetimeTail (ν (.inl 0)) t
  let Q := offLifetimeTail (ν (.inl (Fin.last L))) s
  let X := effectiveProxyRepeatFacePhaseCost j.val j.rev.val U V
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
  have hB := effective_proxy_path_shared_mark_positive j ν hD hU hV (zero_le_one.trans hκ) ht.2 hs.2 hQ
  simp_rw [intervalIntegral.integral_const_mul] at hB
  unfold effectiveProxyProbeProbability
  refine hB.trans ?_
  change (P*Q)*((κ^2)^(j.val+j.rev.val)*κ/D^L)*X≤_
  rw [div_eq_mul_inv,←inv_pow]
  have he : κ^2*((κ^2)^(j.val+j.rev.val)*κ)=κ^(2*L+1:ℕ) := by
    calc
      _ = κ^2*((κ^2)^(j.val+j.rev.val)*κ^(1:ℕ)) := by rw [pow_one]
      _ = _ := by
        rw [←pow_mul,←pow_add,←pow_add]
        congr 1
        have h := Fin.val_rev j
        have hj := j.isLt
        omega
  have hX : 0≤X := effective_proxy_repeat_face_phase_cost_nonneg _ _ hU hV
  calc
    _ ≤ (κ^2*Real.exp (-(U+V)))*(((κ^2)^(j.val+j.rev.val)*κ)*(D⁻¹)^L)*X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity)) hX
    _ = (κ^2*((κ^2)^(j.val+j.rev.val)*κ))*(Real.exp (-(U+V))*X*(D⁻¹)^L) := by ring
    _ ≤ 2*(Real.exp (-(U+V))*X*(D⁻¹)^L) := mul_le_mul_of_nonneg_right (he.trans_le hκL) (by positivity)
    _ = _ := by ring

#print axioms effective_proxy_repeat_face_word_amplitude
end
end JSP960.TrueFourCycle
