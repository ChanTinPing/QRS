module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualChordRank
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedRetainedSize
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.Actual
open scoped Classical BigOperators Topology
noncomputable section

def effectiveProxySignedActualChordIndices (n : ℕ) : Finset ℕ :=
  (effectiveProxyMixedRetainedLengths n).image (fun L=>L-2)

/-- The actual chorded-wheel exception is taken over precisely the
retained log-square lengths of the original physical roster. It
does not pay repeated labels, which use the separate deterministic
bare return bound. -/
theorem effective_proxy_signed_actual_chord_gate {a : ℝ} (ha : 0<a) :
    ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>
        decide (traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r) ∧
          (n:ℝ)^(3/4:ℝ)≤ ∑ k∈effectiveProxySignedActualChordIndices n,
            effectiveProxyActualChordEnvelope n k (t4ActualPrefixHost n r)))
      ≤(n:ℝ)^(-3/20:ℝ) := by
  let c := effectiveProxyNativeShortCoefficient
  have hc : 0≤c := effective_proxy_native_short_coefficient_nonneg
  apply effective_proxy_actual_chord_rank_tail (A:=4*(2*c+1)) (by positivity) ha
    effectiveProxySignedActualChordIndices
  have hLog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  filter_upwards [hLog.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with n hLog hn
  change 1 ≤ Real.log (n:ℝ) at hLog
  intro k hk
  obtain ⟨L,hL,hEq⟩ := mem_image.mp hk
  obtain ⟨j,hj,hj₁,_,hLen⟩ := (effective_proxy_mixed_retained_size hn).2 L hL
  subst L
  have hkj : k=j := by omega
  subst k
  push_cast
  have hLen' : (j:ℝ)+3≤c*(1+Real.log (n:ℝ))^2 := by
    push_cast at hLen
    linarith only [hLen]
  have h₁ : 1≤(1+Real.log (n:ℝ))^2 := by
    nlinarith only [hLog,sq_nonneg (Real.log (n:ℝ))]
  have h₂ : (1+Real.log (n:ℝ))^2≤4*(Real.log (n:ℝ))^2 := by
    nlinarith only [hLog,mul_nonneg (show 0≤Real.log (n:ℝ) by linarith)
      (show 0≤Real.log (n:ℝ)-1 by linarith)]
  calc
    _ ≤ (2*c+1)*(1+Real.log (n:ℝ))^2 := by nlinarith only [hLen',h₁]
    _ ≤ _ := by
      simpa only [mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left h₂
        (show 0≤2*c+1 by positivity)

#print axioms effective_proxy_signed_actual_chord_gate
end
end JSP960.TrueFourCycle
