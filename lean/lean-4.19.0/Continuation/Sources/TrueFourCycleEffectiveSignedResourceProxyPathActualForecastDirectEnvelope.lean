module

public import TrueFourCyclePrefixSignedGradientRank
public import TrueFourCycleDirectNativeCenter
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter Real
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

/-- The actual prefix-predicted q_H lies in the uniform direct-debt band.
This does not use the observed terminal density. -/
theorem effective_proxy_prefix_forecast_direct_envelope_small :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (fun ξ=>decide (nativeC4PrefixPredictedDensity n ξ ∉ Set.Icc 0 (nativeDirectDensityEnvelope 4 n)))) atTop (𝓝 0) := by
  classical
  let b := terminalUniformDegreeExponent/2
  have hb : 0<b := div_pos terminalUniformDegreeExponent_pos (by norm_num)
  have hCast := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hRad : Tendsto nativePrefixCenterRadius atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hb).comp hCast
  have h₂ := ((tendsto_rpow_neg_atTop (show (0:ℝ)<2 by norm_num)).comp hCast).const_mul (4:ℝ)
  have hLim := (hRad.const_mul (8:ℝ)).add h₂
  simp only [mul_zero,add_zero] at hLim
  apply squeeze_zero' _ _ hLim
  · exact Eventually.of_forall fun n=>by
      unfold prob
      exact sum_nonneg fun ξ hξ=>mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
        (by unfold bit; split <;> norm_num)
  · filter_upwards [native_prefix_center_polynomial_any_cut,
      hRad.eventually_le_const (by norm_num : (0:ℝ)<1/4),
      eventually_ge_atTop (1:ℕ)] with n hD hR hn
    let N := (n:ℝ)
    let H := lowerCommonSteps n
    let d := nativeDegreeScale n/N
    have hn1 : (1:ℝ)≤N := by unfold N; exact_mod_cast hn
    have hn0 : 0<N := zero_lt_one.trans_le hn1
    have hd : 0≤d := by unfold d nativeDegreeScale; positivity
    have hRoot : d≤N^(-1/2:ℝ) := by
      unfold d nativeDegreeScale
      calc
        _ ≤ Real.sqrt N/N := div_le_div_of_nonneg_right
          (Real.sqrt_le_sqrt (by change N / 2 ≤ N; linarith only [hn0.le])) hn0.le
        _ = _ := by
          rw [Real.sqrt_eq_rpow]
          conv_lhs => rhs; rw [← Real.rpow_one N]
          rw [← Real.rpow_sub hn0]
          congr 1
          norm_num
    have hCap : 2*d≤nativeDirectDensityEnvelope 4 n := by
      unfold nativeDirectDensityEnvelope
      change 2*d≤4*N^(-(1:ℝ)/2)
      have hp := Real.rpow_nonneg hn0.le (-1/2)
      nlinarith only [hRoot,hp]
    let P := actualRankLaw (physicalCompleteOffers n)
    refine (prob_mono_on P _ _ (fun ξ _ hξ=>?_)).trans (hD H)
    apply decide_eq_true
    apply le_of_not_gt
    intro hBad
    have hAbs : |nativeC4PrefixPredictedDensity n ξ-d| < d := by
      have HH : 4*nativePrefixCenterRadius n*d≤d := by
        linarith only [mul_le_mul_of_nonneg_right hR hd]
      exact lt_of_lt_of_le hBad HH
    have H' : |nativeC4PrefixPredictedDensity n ξ|≤2*d := by
      have H₁ := abs_add_le (nativeC4PrefixPredictedDensity n ξ-d) d
      rw [sub_add_cancel,abs_of_nonneg hd] at H₁
      exact H₁.trans (by linarith only [hAbs])
    have hq₀ : 0 ≤ nativeC4PrefixPredictedDensity n ξ := by
      linarith only [(abs_lt.mp hAbs).1]
    exact (of_decide_eq_true hξ) ⟨hq₀,(le_abs_self _).trans (H'.trans hCap)⟩

#print axioms effective_proxy_prefix_forecast_direct_envelope_small
end
end JSP960.TrueFourCycle
