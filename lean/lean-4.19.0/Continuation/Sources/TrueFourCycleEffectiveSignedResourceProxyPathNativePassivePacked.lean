module

public import TrueFourCycleNativeShortConeCovariance
public import TrueFourCycleEffectiveSignedResourceProxyPathSectorPacked
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open scoped BigOperators Classical
noncomputable section

/-- Match the historical native effective cell's exact passive factor
to the packed signed path expansion. The passive horizon can be zero;
the literal off-lifetime tail, not a guessed extra Q, multiplies every
cut. No interchange of the active labels is made. -/
theorem effective_proxy_native_passive_cone_packed
    {L : ℕ} (μ : Fin L→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (ρ : Measure ℝ) (t s u : ℝ) :
    let P := (Measure.pi μ).prod (Measure.pi ν)
    let S (k : Fin (L+1)) := ∫ x,
      effectiveVertexMeetingMarkKernel (show k.val+(L-k.val)=L by omega) ν t s x ∂Measure.pi μ
    let J (j : Fin L) := (P (EffectiveJointProbeEvent (j.val+1) (j.rev.val+1) t s)).toReal
    let R (k l : Fin (L+1)) := (P (EffectiveLeftProbeEvent k.val t)).toReal*
      (P (EffectiveRightProbeEvent l.val s)).toReal
    effectivePassiveConeMoment μ ν ρ t s u =
      offLifetimeTail ρ u*
        ((-1:ℝ)^L*(∑ k,S k)+(-1:ℝ)^(L+1)*(∑ j,J j) -
        (∑ k : Fin (L+1),∑ l : Fin (L+1),
          if L+1≤k.val+l.val then (-1:ℝ)^(k.val+l.val)*R k l else 0)) := by
  intro P S J R
  have hI : (fun y : ℝ=>pathBoolWeight (decide (u<y)))=
      (Ioi u).indicator (fun _=>(1:ℝ)) := by
    funext y
    by_cases H : u<y <;> simp [pathBoolWeight,H,Set.indicator]
  have hPass : (∫ y,pathBoolWeight (decide (u<y)) ∂ρ)=offLifetimeTail ρ u := by
    rw [hI,integral_indicator measurableSet_Ioi,integral_const]
    simp [offLifetimeTail,Measure.real]
  unfold effectivePassiveConeMoment
  dsimp only
  rw [hPass,←effective_finite_path_covariance_expansion t s μ ν,
    effective_proxy_path_covariance_packed t s μ ν]

#print axioms effective_proxy_native_passive_cone_packed
end
end JSP960.TrueFourCycle
