module

public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoExtraStoppedAll
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

def offNativeTwoExtraBandWidth (L N i : ℕ) : ℝ :=
  if actualCut (3/20:ℝ) N≤ i then offNativeMinimalTwoExtraWidth L N i else 0

theorem off_native_minimal_two_extra_actual_harmonic (L : ℕ) :
    Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),
      (2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
        offNativeTwoExtraBandWidth L N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  have hMain := (off_native_multi_disjoint_actual_harmonic L).const_mul (2:ℝ)
  rw [mul_zero] at hMain
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMain
  · filter_upwards [off_short_release_actual_harmonic_grid,eventually_ge_atTop (12:ℕ)] with N hM hN
    have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    refine div_nonneg (sum_nonneg fun i hi=>?_ ) (by positivity)
    have hi' : i≤lowerCommonSteps N := (mem_range.mp hi).le
    have hHi := (wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi').2.2.1
    have hH := (Real.rpow_pos_of_pos hN0 _).trans_le hHi
    have hm : 0<lowerCommonM₀ N-3*(i:ℝ) := by
      have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi'
      linarith only [hM.1,hiR]
    have hC : 0≤offShortReleaseGradientBound N i := by unfold offShortReleaseGradientBound bflSignedWeight; positivity
    have hD : 0≤offShortReleaseLiveFloor N i := by
      change 0≤(lowerCommonM₀ N-3*(i:ℝ))*wheelCutDensity N (lowerCommonM₀ N) i/6
      exact div_nonneg (mul_nonneg hm.le hH.le) (by norm_num)
    apply mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hC) hD)
    unfold offNativeTwoExtraBandWidth
    split
    · rename_i hBand
      obtain ⟨hp,_,_⟩ := off_native_actual_lower_band_paid_density N i hN hBand hi'
      have he : degreeAuxMass N i/degreeAuxMass N 0=residualFraction (lowerCommonM₀ N) i := by
        simp [degreeAuxMass,residualFraction,lowerCommonM₀]
      unfold offNativeMinimalTwoExtraWidth
      rw [he]
      unfold degreeGateModelQ
      positivity
    · exact le_rfl
  · filter_upwards [off_short_release_actual_harmonic_grid,eventually_ge_atTop (12:ℕ)] with N hM hN
    have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hN1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
    rw [←mul_div_assoc,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i hi
    have hi' : i≤lowerCommonSteps N := (mem_range.mp hi).le
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    have hHi := (wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi').2.2.1
    have hH : 0<h := (Real.rpow_pos_of_pos hN0 _).trans_le hHi
    have hm : 0<lowerCommonM₀ N-3*(i:ℝ) := by
      have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi'
      linarith only [hM.1,hiR]
    have hC : 0≤offShortReleaseGradientBound N i := by unfold offShortReleaseGradientBound bflSignedWeight; positivity
    have hD : 0≤offShortReleaseLiveFloor N i := by
      change 0≤(lowerCommonM₀ N-3*(i:ℝ))*wheelCutDensity N (lowerCommonM₀ N) i/6
      positivity
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg (by norm_num) hC) hD)
    unfold offNativeTwoExtraBandWidth
    split
    · rename_i hBand
      obtain ⟨hp,_,hSmall⟩ := off_native_actual_lower_band_paid_density N i hN hBand hi'
      let p := residualFraction (lowerCommonM₀ N) i
      have he : degreeAuxMass N i/degreeAuxMass N 0=p := by
        simp [degreeAuxMass,p,residualFraction,lowerCommonM₀]
      have hPct : (N:ℝ)*p^2=h := by rfl
      have hpH : p*h≤8 := by
        rw [←hPct]
        exact hSmall.trans (by
          have hh := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num : (-1/20:ℝ)≤0)
          linarith)
      let Z : ℝ := Real.exp 4*degreeGateModelQ h 1*(N:ℝ)*h*((offShortReleaseCutoff L N:ℝ)+2)^12
      have hZ : 0≤Z := by unfold Z degreeGateModelQ; positivity
      unfold offNativeMinimalTwoExtraWidth
      rw [he]
      change 3456*Real.exp 4*degreeGateModelQ h 1*(N:ℝ)*h^2*p*
        ((offShortReleaseCutoff L N:ℝ)+2)^12≤2*offNativeMultiDisjointWidth L N i
      calc
        _ = 3456*Z*(p*h) := by unfold Z; ring
        _ ≤ 3456*Z*8 := mul_le_mul_of_nonneg_left hpH (by positivity)
        _ = _ := by unfold Z offNativeMultiDisjointWidth h; ring
    · unfold offNativeMultiDisjointWidth degreeGateModelQ
      positivity

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
