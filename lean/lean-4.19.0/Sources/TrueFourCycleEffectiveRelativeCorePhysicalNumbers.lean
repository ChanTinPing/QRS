module

public import TrueFourCycleEffectiveRelativeCorePhysicalInputs
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology
noncomputable section

set_option maxHeartbeats 1500000 in
theorem effective_core_physical_numbers {v : ℝ} (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
      let X := (N:ℝ)^v
      let h := sharedBFLD N i
      let R := degreeGateNormHorizon h
      let δ := 2200*X^3*nativeDegreeMovingStripe N i
      0<h ∧ 1≤X ∧ 0≤R ∧ R≤X ∧ 0≤δ ∧
        X^5/h≤1/10^12 ∧ X^2*δ≤1/1000 ∧ 8*R/h≤1/4 := by
  have hGamma : 0<canonicalBFLGamma := by norm_num [canonicalBFLGamma,canonicalBFLM]
  have hPow : v*(5:ℝ)<canonicalBFLGamma := by linarith only [hGamma,hvε]
  filter_upwards [native_moving_stripe_jet_feasible v hv hvε,
    native_moving_stripe_uniform_small v 1 (1/10^12) 5 (by norm_num) (by norm_num) (by exact_mod_cast hPow),
    native_moving_stripe_uniform_small v 2200 (1/1000) 5 (by norm_num) (by norm_num) (by exact_mod_cast hPow),
    eventually_ge_atTop (12:ℕ)] with N hF hTiny hSmall hN
  intro i hi X h R δ
  obtain ⟨h1,hX,hInv,_,_,hRX,_,_,_⟩ := hF i hi
  have hh : 0<h := zero_lt_one.trans_le h1
  have hR : 0≤R := (degree_gate_normal_horizon_pos h hh).le
  have hX₀ : 0≤X := zero_le_one.trans hX
  have hζ : 0≤nativeDegreeMovingStripe N i := (one_div_nonneg.mpr hh.le).trans hInv
  have hδ : 0≤δ := by unfold δ; positivity
  obtain ⟨_,_,hRt,_,_⟩ := native_moving_stripe_pointwise N hN i hi
  have hTiny' : X^5/h≤1/10^12 := by
    rw [div_eq_mul_one_div]
    have H := mul_le_mul_of_nonneg_left (hRt.trans (le_add_of_nonneg_left hζ)) (pow_nonneg hX₀ 5)
    exact H.trans (by simpa only [one_mul] using hTiny i hi)
  have hSmall' : X^2*δ≤1/1000 := by
    calc
      _ = 2200*X^5*nativeDegreeMovingStripe N i := by unfold δ; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (one_div_nonneg.mpr (Real.sqrt_nonneg h))) (by positivity)).trans (hSmall i hi)
  have hCap : 8*R/h≤1/4 := by
    have hPow₁ := pow_le_pow_right₀ hX (show (1:ℕ)≤5 by norm_num)
    have H : R≤X^5 := hRX.trans (by simpa only [pow_one] using hPow₁)
    have H' := (div_le_div_of_nonneg_right H hh.le).trans hTiny'
    linarith only [H',show 8*R/h=8*(R/h) by ring]
  exact ⟨hh,hX,hR,hRX,hδ,hTiny',hSmall',hCap⟩

#print axioms effective_core_physical_numbers
end
end JSP960.TrueFourCycle
