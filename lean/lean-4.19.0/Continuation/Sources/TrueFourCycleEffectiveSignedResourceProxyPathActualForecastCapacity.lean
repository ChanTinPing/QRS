module

public import TrueFourCyclePrefixSignedGradientRank
public import TerminalDegreeLateEnergyThinSameMPrefixCapacity
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter Real
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

theorem effective_proxy_c4_capacity_lower {n : ℕ} (hn : 6 ≤ n) {q : ℝ}
    (hq : (1/4:ℝ)*(n:ℝ)^(-1/2:ℝ) ≤ q) :
    (n:ℝ)^(3/2:ℝ)/65536 ≤ nativeC4DensityCapacity n q := by
  let N := (n:ℝ)
  have hN : 6 ≤ N := by unfold N; exact_mod_cast hn
  have hN₀ : 0 < N := by linarith
  have h₁ : 0 ≤ N-1 := by linarith
  have h₂ : 0 ≤ N-2 := by linarith
  have h₃ : 0 ≤ N-3 := by linarith
  have H : N*(N/2)*(N/2)*(N/2) ≤ N*(N-1)*(N-2)*(N-3) := by
    gcongr <;> linarith
  have h₀ : 0 ≤ (1/4:ℝ)*N^(-1/2:ℝ) := by positivity
  have hq₅ := pow_le_pow_left₀ h₀ hq 5
  have hP :
      (N*(N/2)*(N/2)*(N/2))*(((1/4:ℝ)*N^(-1/2:ℝ))^5)/8 ≤
      N*(N-1)*(N-2)*(N-3)*q^5/8 := by
    exact div_le_div_of_nonneg_right (mul_le_mul H hq₅ (by positivity) (by positivity))
      (by norm_num)
  have hEq :
      (N*(N/2)*(N/2)*(N/2))*(((1/4:ℝ)*N^(-1/2:ℝ))^5)/8 =
        N^(3/2:ℝ)/65536 := by
    calc
      _ = (N^4 * (N^(-1/2:ℝ))^5)/65536 := by ring
      _ = _ := by
        rw [←Real.rpow_natCast N 4, ←Real.rpow_natCast (N^(-1/2:ℝ)) 5,
          ←Real.rpow_mul hN₀.le, ←Real.rpow_add hN₀]
        norm_num
  rw [hEq] at hP
  exact hP

/-- The same forecast used by the natural conditional score has capacity
at least a fixed multiple of the raw n^(3/2) scale. -/
theorem effective_proxy_actual_forecast_capacity_small :
    Tendsto (fun n : ℕ => prob (actualRankLaw (physicalCompleteOffers n))
      (fun ξ => decide (nativeC4DensityCapacity n (nativeC4PrefixPredictedDensity n ξ) <
        (n:ℝ)^(3/2:ℝ)/65536))) atTop (𝓝 0) := by
  classical
  let b := terminalUniformDegreeExponent/2
  have hb : 0 < b := div_pos terminalUniformDegreeExponent_pos (by norm_num)
  have hcast := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hRad : Tendsto nativePrefixCenterRadius atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hb).comp hcast
  have hn₂ := ((tendsto_rpow_neg_atTop (show (0:ℝ)<2 by norm_num)).comp hcast).const_mul (4:ℝ)
  have hLim := (hRad.const_mul (8:ℝ)).add hn₂
  simp only [mul_zero,add_zero] at hLim
  apply squeeze_zero' _ _ hLim
  · exact Eventually.of_forall fun n => by
      unfold prob
      exact sum_nonneg fun ξ hξ => mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
        (by unfold bit; split <;> norm_num)
  · filter_upwards [native_prefix_center_polynomial_any_cut,
      hRad.eventually_le_const (by norm_num : (0:ℝ)<1/8),
      eventually_ge_atTop (6:ℕ)] with n hPred hR hn
    let N := (n:ℝ)
    let d := nativeDegreeScale n/N
    let H := lowerCommonSteps n
    have hN : 0 < N := by unfold N; exact_mod_cast (show 0<n by omega)
    have hd : 0 ≤ d := by unfold d nativeDegreeScale; positivity
    have hdLo : (1/2:ℝ)*N^(-1/2:ℝ) ≤ d := by
      unfold d nativeDegreeScale
      have hS : Real.sqrt N/2 ≤ Real.sqrt (N/2) := by
        rw [Real.sqrt_div hN.le]
        have h₂ : 0 < Real.sqrt (2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
        have h₂L : Real.sqrt (2:ℝ) ≤ 2 := by
          calc
            _ ≤ Real.sqrt (4:ℝ) := Real.sqrt_le_sqrt (by norm_num)
            _ = _ := by norm_num
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg N) h₂ h₂L
      calc
        _ = (Real.sqrt N/2)/N := by
          rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg hN.le,←Real.sqrt_eq_rpow,
            ←Real.sqrt_div_self]
          ring
        _ ≤ _ := div_le_div_of_nonneg_right hS hN.le
    refine (prob_mono_on (actualRankLaw (physicalCompleteOffers n)) _ _ (fun ξ _ hξ => ?_)).trans (hPred H)
    apply decide_eq_true
    apply le_of_not_gt
    intro hSafe
    have hdQ : |nativeC4PrefixPredictedDensity n ξ-d| < d/2 :=
      lt_of_lt_of_le hSafe (by linarith only [mul_le_mul_of_nonneg_right hR hd])
    have hLo : (1/4:ℝ)*N^(-1/2:ℝ) ≤ nativeC4PrefixPredictedDensity n ξ := by
      linarith only [(abs_lt.mp hdQ).1,hdLo]
    exact (not_lt_of_ge (effective_proxy_c4_capacity_lower hn hLo)) (of_decide_eq_true hξ)

end
end JSP960.TrueFourCycle
