module

public import TrueFourCycleEffectiveSignedResourceProxyPathRepeatFaceAmplitude
public import TrueFourCycleEffectiveSignedResourceProxyPathBoundarySpokePacket
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical BigOperators Interval
noncomputable section

def effectiveProxyRepeatBoundaryPhaseCost (p : ℕ) (U : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..U,Real.exp x*((U-x)^p/(p.factorial:ℝ))

theorem effective_proxy_repeat_boundary_scalar {p : ℕ} {D U V W κ X Y : ℝ}
    (hD : 0<D) (hW : 0≤W) (hκ : 1≤κ) (hκL : κ^(2*(p+1)+1:ℕ)≤2)
    (hX : 0≤X ∧ X≤κ*Real.exp (-U)) (hY : 0≤Y ∧ Y≤κ*Real.exp (-V)) :
    (∫ x in (0:ℝ)..W,(X*Y)*((κ^2)^p*κ/D^(p+1))*
      (Real.exp x*((W-x)^p/(p.factorial:ℝ))))≤
      (2*Real.exp (-(U+V))*effectiveProxyRepeatBoundaryPhaseCost p W)*(D⁻¹)^(p+1) := by
  let Z := effectiveProxyRepeatBoundaryPhaseCost p W
  have hZ : 0≤Z := by
    unfold Z effectiveProxyRepeatBoundaryPhaseCost
    apply intervalIntegral.integral_nonneg hW
    intro x hx
    have hh : 0≤W-x := sub_nonneg.mpr hx.2
    positivity
  have hXY : X*Y≤κ^2*Real.exp (-(U+V)) := by
    refine (mul_le_mul hX.2 hY.2 hY.1 (by positivity)).trans_eq ?_
    rw [show -(U+V)=-U + -V by ring,Real.exp_add]
    ring
  have hκE : κ^2*((κ^2)^p*κ)=κ^(2*(p+1)+1:ℕ) := by
    calc
      _ = κ^2*((κ^2)^p*κ^(1:ℕ)) := by rw [pow_one]
      _ = _ := by rw [←pow_mul,←pow_add,←pow_add]; congr 1;omega
  rw [intervalIntegral.integral_const_mul,div_eq_mul_inv,←inv_pow]
  calc
    _ ≤ (κ^2*Real.exp (-(U+V)))*(((κ^2)^p*κ)*(D⁻¹)^(p+1))*Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXY (by positivity)) hZ
    _ = (κ^2*((κ^2)^p*κ))*(Real.exp (-(U+V))*Z*(D⁻¹)^(p+1)) := by ring
    _ ≤ 2*(Real.exp (-(U+V))*Z*(D⁻¹)^(p+1)) :=
      mul_le_mul_of_nonneg_right (hκE.trans_le hκL) (by positivity)
    _ = _ := by ring

/-- Take both genuine empty-arm boundaries separately; only the
moving arm contributes a chronological phase budget, and the
other arm keeps its own original physical read horizon. -/
theorem effective_proxy_repeat_boundary_word_amplitudes {p : ℕ}
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    {D U V κ : ℝ} (hD : 0<D) (hU : 0≤U) (hV : 0≤V)
    (hκ : 1≤κ) (hκL : κ^(2*(p+1)+1:ℕ)≤2)
    (ht : effectiveLinkPhysicalTime D U∈Icc (0:ℝ) 1)
    (hs : effectiveLinkPhysicalTime D V∈Icc (0:ℝ) 1)
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let μ := fun _ : Fin (p+1)=>clockMeasure
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    (|∫ w,effectiveVertexMeetingMarkKernel (Nat.add_zero (p+1)) ν t s w ∂Measure.pi μ| ≤
      (2*Real.exp (-(U+V))*effectiveProxyRepeatBoundaryPhaseCost p U)*(D⁻¹)^(p+1)) ∧
    (|∫ w,effectiveVertexMeetingMarkKernel (Nat.zero_add (p+1)) ν t s w ∂Measure.pi μ| ≤
      (2*Real.exp (-(U+V))*effectiveProxyRepeatBoundaryPhaseCost p V)*(D⁻¹)^(p+1)) := by
  intro μ t s
  have hP : offLifetimeTail (ν (.inl 0)) t≤κ*Real.exp (-U) := by
    have H := hQ (.inl 0) t ht
    rw [effective_proxy_safe_profile_phase hD hU] at H
    exact H
  have hS : offLifetimeTail (ν (.inl (Fin.last (p+1)))) s≤κ*Real.exp (-V) := by
    have H := hQ (.inl (Fin.last (p+1))) s hs
    rw [effective_proxy_safe_profile_phase hD hV] at H
    exact H
  have hκ₀ : 0≤κ := by linarith
  constructor
  · exact (effective_proxy_path_right_empty_positive ν hD hU hV hκ₀ ht.2 hs.2 hQ).trans
      (effective_proxy_repeat_boundary_scalar hD hU hκ hκL ⟨ENNReal.toReal_nonneg,hP⟩
        ⟨ENNReal.toReal_nonneg,hS⟩)
  · refine (effective_proxy_path_left_empty_positive ν hD hU hV hκ₀ ht.2 hs.2 hQ).trans ?_
    rw [add_comm U V]
    exact effective_proxy_repeat_boundary_scalar hD hV hκ hκL ⟨ENNReal.toReal_nonneg,hS⟩
      ⟨ENNReal.toReal_nonneg,hP⟩

#print axioms effective_proxy_repeat_boundary_word_amplitudes
end
end JSP960.TrueFourCycle
