module

public import TrueFourCycleRestoreSingleGateActual
public import TrueFourCycleRestoreSupportAggregate
public import TrueFourCycleRestoreResidualFold
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Topology Classical
noncomputable section

def restoreSignedForecastRadius (n : ℕ) : ℝ := 4*nativePrefixCenterRadius n

theorem restore_center_radius_tends_zero :
    Tendsto nativePrefixCenterRadius atTop (𝓝 0) := by
  unfold nativePrefixCenterRadius
  exact (tendsto_rpow_neg_atTop (by have h := terminalUniformDegreeExponent_pos; positivity)).comp
    tendsto_natCast_atTop_atTop

theorem restore_cut_density_tends_top : Tendsto lowerCommonD atTop atTop := by
  have hE : 0<2*sharedCutEta := by norm_num [sharedCutEta]
  refine tendsto_atTop_mono' _ ?_
    ((tendsto_rpow_atTop hE).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (12:ℕ)] with n hn
  exact (integer_cut_polynomial_corridor sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn).2.2.1

theorem restore_passive_stripe_radius_tends_zero :
    Tendsto restorePassiveStripeRadius atTop (𝓝 0) := by
  have hMcut : 1/(canonicalBFLM:ℝ)≤1/10000000000 := by norm_num [canonicalBFLM]
  have hΓ : 0<canonicalBFLGamma := by norm_num [canonicalBFLGamma,canonicalBFLM]
  have ha := native_c4_cut_a_pos
  let C := bflSignedWeight canonicalBFLM 1 0
  have hC : 0≤C := by unfold C bflSignedWeight; positivity
  have hZ : Tendsto (fun n=>sharedBFLζ n canonicalBFLM canonicalBFLGamma (lowerCommonSteps n)) atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [eventually_ge_atTop (12:ℕ)] with n hn
      exact (sharedBFL_zeta_bound hn (show lowerCommonSteps n≤sharedBFLH n from le_rfl) hMcut).1.le
    · filter_upwards [eventually_ge_atTop (12:ℕ)] with n hn
      exact (sharedBFL_zeta_bound hn (show lowerCommonSteps n≤sharedBFLH n from le_rfl) hMcut).2
    · exact (tendsto_rpow_neg_atTop hΓ).comp tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun n : ℕ=>(n:ℝ)^(-canonicalBFLError)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have hN : Tendsto (fun n : ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero).comp tendsto_natCast_atTop_atTop
  have hSig := ((hZ.const_mul C).add (hA.const_mul 2)).add hN
  simp only [C,mul_zero,zero_add] at hSig
  exact hSig

theorem eventually_restore_cut_fraction_le_half : ∀ᶠ n : ℕ in atTop,t4CutP n≤1/2 := by
  have hE : 0<1/2-sharedCutEta := by norm_num [sharedCutEta]
  have hR : Tendsto (fun n : ℕ=>(2:ℝ)*(n:ℝ)^(-(1/2-sharedCutEta))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop hE).comp tendsto_natCast_atTop_atTop).const_mul (2:ℝ)
  filter_upwards [hR.eventually_le_const (show (0:ℝ)<1/2 by norm_num),
    eventually_ge_atTop (12:ℕ)] with n hSmall hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h := (integer_cut_polynomial_corridor sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn).2.1
  change t4CutP n≤_ at h
  rw [mul_div_assoc,←Real.rpow_sub hn0] at h
  exact h.trans (by simpa only [neg_sub] using hSmall)

theorem restore_signed_same_guard_deterministic (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ w : PrefixTrace (lowerCommonSteps n),
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) w →
      |nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)-restoreNominalCenter n| ≤
        restoreSignedForecastRadius n*restoreNominalCenter n →
      |cycleFold (restoreSingleGateActualAxis n (host (physicalCompleteGraph n) w))| ≤
        ε*(n:ℝ)^(3/2:ℝ) := by
  let e := restorePassiveStripeRadius
  let r := restoreSignedForecastRadius
  let δ (n : ℕ) := 2*r n+(2*lowerCommonD n)⁻¹
  let A (n : ℕ) := 40*(3*e n+7*δ n+5/lowerCommonD n)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h := restore_center_radius_tends_zero.const_mul (4:ℝ)
    simp only [mul_zero] at h
    exact h
  have hi : Tendsto (fun n=>(lowerCommonD n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp restore_cut_density_tends_top
  have hi' : Tendsto (fun n=>(2*lowerCommonD n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_inv_rev,mul_comm,mul_zero,zero_mul] using hi.const_mul (2:ℝ)⁻¹
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,mul_zero,zero_add] using (hr.const_mul 2).add hi'
  have hA : Tendsto A atTop (𝓝 0) := by
    simpa only [A,e,div_eq_mul_inv,mul_zero,zero_add] using
      (((restore_passive_stripe_radius_tends_zero.const_mul 3).add (hδ.const_mul 7)).add
        (hi.const_mul 5)).const_mul (40:ℝ)
  have hMcut : 1/(canonicalBFLM:ℝ)≤1/10000000000 := by norm_num [canonicalBFLM]
  filter_upwards [native_terminal_integer_bounds,eventually_restore_cut_fraction_le_half,
    hr.eventually_le_const zero_lt_one,restore_passive_stripe_radius_tends_zero.eventually_le_const zero_lt_one,
    hδ.eventually_le_const zero_lt_one,hA.eventually_le_const hε,eventually_ge_atTop (12:ℕ)] with n hNums hp hr1 he1 hd1 hA hn
  intro w hW hForecast
  let G := host (physicalCompleteGraph n) w
  have hEnd := native_c4_trace_endpoint (nativeC4Strong n) w hW
  have hB : nativeC4Base n (lowerCommonSteps n) G := by simpa only [Nat.zero_add] using hEnd.1
  have he0 : 0≤e n := by
    have hZ := (sharedBFL_zeta_bound (γ:=canonicalBFLGamma) hn (show lowerCommonSteps n≤sharedBFLH n from le_rfl) hMcut).1
    unfold e restorePassiveStripeRadius bflSignedWeight
    positivity
  have hr0 : 0≤r n := by unfold r restoreSignedForecastRadius nativePrefixCenterRadius; positivity
  refine (restore_actual_single_gate_axis_bound n hn G hB.1.1 hB.2 (r n)
      ⟨hr0,hr1⟩ hForecast hNums.1 hp ⟨he0,he1⟩ hd1).trans ?_
  change 40*(n:ℝ)^(3/2:ℝ)*(3*e n+7*δ n+5/lowerCommonD n)≤ε*(n:ℝ)^(3/2:ℝ)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hA (by positivity)

end
end JSP960.TrueFourCycle
