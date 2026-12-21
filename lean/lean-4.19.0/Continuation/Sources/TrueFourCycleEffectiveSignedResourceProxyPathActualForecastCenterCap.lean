module

public import TrueFourCyclePrefixSignedGradientRank
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter Real
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

private theorem prefix_center_cap_bound (N : ℝ) (hn0 : 0<N) (hPow : 2≤N^(1/200:ℝ)) :
    2*(Real.sqrt (N/2)/N) ≤ N^(-99/200:ℝ) := by
  have hRoot : Real.sqrt (N/2)/N≤N^(-1/2:ℝ) := by
    calc
      _ ≤ Real.sqrt N/N := div_le_div_of_nonneg_right
        (Real.sqrt_le_sqrt (half_le_self hn0.le)) hn0.le
      _ = _ := by rw [Real.sqrt_eq_rpow,div_eq_mul_inv,←Real.rpow_neg_one,
        ←Real.rpow_add hn0]; congr 1; ring
  refine (mul_le_mul_of_nonneg_left hRoot (by norm_num : (0:ℝ)≤2)).trans ?_
  have HH := mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hn0.le (-1/2))
  rwa [←Real.rpow_add hn0, show (1/200:ℝ)+ -1/2 = -99/200 by norm_num] at HH

private theorem prefix_center_cap_event (d r x B : ℝ) (hd : 0≤d) (hr : r≤1/4)
    (hCap : 2*d≤B) (h : B < |x|) : 4*r*d ≤ |x-d| := by
  have h₁ := abs_add_le (x-d) d
  rw [sub_add_cancel,abs_of_nonneg hd] at h₁
  linarith only [mul_le_mul_of_nonneg_right hr hd,h,hCap,h₁]

private theorem prefix_center_cap_prob {n : ℕ}
    (hn : 1≤n) (hPow : 2≤(n:ℝ)^(1/200:ℝ)) (hR : nativePrefixCenterRadius n≤1/4) :
    prob (actualRankLaw (physicalCompleteOffers n))
      (fun ξ=>decide ((n:ℝ)^(-99/200:ℝ) < |nativeC4PrefixPredictedDensity n ξ|)) ≤
    prob (actualRankLaw (physicalCompleteOffers n))
      (fun ξ : ActualRank (physicalCompleteOffers n) =>decide (4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ))≤
        |nativePrefixCenterAt n (lowerCommonSteps n) ξ-nativeDegreeScale n/(n:ℝ)|)) := by
  apply prob_mono_on
  intro ξ _ hξ
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  apply decide_eq_true
  exact prefix_center_cap_event (nativeDegreeScale n/(n:ℝ)) (nativePrefixCenterRadius n)
    (nativePrefixCenterAt n (lowerCommonSteps n) ξ) ((n:ℝ)^(-99/200:ℝ))
    (div_nonneg (Real.sqrt_nonneg _) hn0.le) hR
    (prefix_center_cap_bound _ hn0 hPow) (of_decide_eq_true hξ)

/-- The center needed for the vertex-matrix row payment is the true
prefix-predicted density q_H itself; no empirical recentering is used. -/
theorem effective_proxy_prefix_forecast_center_cap_small :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (fun ξ=>decide ((n:ℝ)^(-99/200:ℝ) < |nativeC4PrefixPredictedDensity n ξ|))) atTop (𝓝 0) := by
  classical
  let b := terminalUniformDegreeExponent/2
  have hb : 0<b := div_pos terminalUniformDegreeExponent_pos (by norm_num)
  have hCast := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hRad : Tendsto nativePrefixCenterRadius atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hb).comp hCast
  have hPow := ((tendsto_rpow_atTop (show (0:ℝ)<1/200 by norm_num)).comp hCast).eventually_ge_atTop (2:ℝ)
  have h₂ := ((tendsto_rpow_neg_atTop (show (0:ℝ)<2 by norm_num)).comp hCast).const_mul (4:ℝ)
  have hLim := (hRad.const_mul (8:ℝ)).add h₂
  simp only [mul_zero,add_zero] at hLim
  apply squeeze_zero' _ _ hLim
  · exact Eventually.of_forall fun n=>by
      unfold prob
      exact sum_nonneg fun ξ hξ=>mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
        (by unfold bit; split <;> norm_num)
  · filter_upwards [native_prefix_center_polynomial_any_cut,hPow,
      hRad.eventually_le_const (by norm_num : (0:ℝ)<1/4),
      eventually_ge_atTop (1:ℕ)] with n hD hPow hR hn
    exact (prefix_center_cap_prob hn hPow hR).trans (hD (lowerCommonSteps n))

#print axioms effective_proxy_prefix_forecast_center_cap_small
end
end JSP960.TrueFourCycle
