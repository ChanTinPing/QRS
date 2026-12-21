module

public import TrueFourCycleEffectiveSignedResourceProxyPathRepeatBoundaryScalar
public import TrueFourCycleEffectiveSignedResourceProxyPathMainProbeRebase
public import TrueFourCycleEffectiveSignedResourceProxyPathBoundarySpokePacket
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical BigOperators Interval
noncomputable section

/-- Take both genuine empty-arm boundaries separately; only the
moving arm contributes a chronological phase budget, and the
other arm keeps its own original physical read horizon. -/
theorem effective_proxy_trim_positive_boundary_word_amplitudes {p : ℕ}
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    {D U V κ : ℝ} (hD : 0<D) (hU : 0≤U) (hV : 0≤V)
    (hκ : 1≤κ) (hκL : κ^(2*(p+1)+1:ℕ)≤2)
    (ht : effectiveLinkPhysicalTime D U∈Icc (0:ℝ) 1)
    (hs : effectiveLinkPhysicalTime D V∈Icc (0:ℝ) 1)
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let μ := fun _ : Fin (p+1)=>clockMeasure
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    (effectiveProxyProbeProbability μ ν (p+1) 0 t s ≤ (2*U)*(D⁻¹)^(p+1)) ∧
    (effectiveProxyProbeProbability μ ν 0 (p+1) t s ≤ (2*V)*(D⁻¹)^(p+1)) := by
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
  obtain ⟨B₁,B₂⟩ := effective_proxy_repeat_boundary_amplitude_scalar p hU hV
  unfold effectiveProxyProbeProbability
  rw [effective_probe_joint_probability_integral,effective_probe_joint_probability_integral]
  constructor
  · exact (le_abs_self _).trans ((effective_proxy_path_right_empty_joint_positive ν
      hD hU hV hκ₀ ht.2 hs.2 hQ).trans
      ((effective_proxy_repeat_boundary_scalar hD hU hκ hκL
        ⟨ENNReal.toReal_nonneg,hP⟩ ⟨ENNReal.toReal_nonneg,hS⟩).trans
        (mul_le_mul_of_nonneg_right B₁ (by positivity))))
  · refine (le_abs_self _).trans ((effective_proxy_path_left_empty_joint_positive ν
      hD hU hV hκ₀ ht.2 hs.2 hQ).trans ?_)
    have H := effective_proxy_repeat_boundary_scalar hD hV hκ hκL
      ⟨ENNReal.toReal_nonneg,hS⟩ ⟨ENNReal.toReal_nonneg,hP⟩
    rw [add_comm V U] at H
    exact H.trans (mul_le_mul_of_nonneg_right B₂ (by positivity))

#print axioms effective_proxy_trim_positive_boundary_word_amplitudes
end
end JSP960.TrueFourCycle
