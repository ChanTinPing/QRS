module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkCommonDepth
public import TrueFourCycleIndependentOffNativeTrueLongRootForkSignedClockEnvelope
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set Real JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

def offLongRootV : ℝ := longInjectiveGradGain/512

theorem off_long_root_actual_clock_numbers :
    ∀ᶠ N : ℕ in atTop,∀ i≤sharedBFLH N,
      let h := sharedBFLD N i
      let S := degreeGateNormHorizon h
      let X := (N:ℝ)^offLongRootV
      let J := longInjectiveMiddleLogCut N 10
      let δ := longInjectiveDelta N i
      1≤h ∧ 0≤δ ∧ δ≤1 ∧ 1≤X ∧ 0≤S ∧ S≤Real.log (N:ℝ) ∧ S≤X ∧ 1/h≤δ ∧
        3200*X^2*(1000*X^3*δ)≤1 ∧ 20000*((J+1:ℕ):ℝ)*X^3*δ≤1 := by
  let W := bflSignedWeight canonicalBFLM 1 0
  let v := offLongRootV
  have hv : 0<v := by
    exact div_pos (longInjective_exponents.1.trans longInjective_exponents.2.1) (by norm_num)
  have h5 : 5*v<longInjectiveGamma := by
    norm_num [v,offLongRootV,longInjectiveGradGain,longInjectiveGamma,longInjectiveEta,longInjectiveSlack,
      terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hPow := ((tendsto_rpow_neg_atTop (show 0<longInjectiveGamma-5*v by linarith)).comp
    tendsto_natCast_atTop_atTop).const_mul W
  rw [mul_zero] at hPow
  have hLittle := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop).eventually
      ((isLittleO_log_rpow_atTop hv).bound (show (0:ℝ)<1 by norm_num))
  filter_upwards [eventually_longInjective_logCut_under_power 10 v (by norm_num) hv,hLittle,
    hPow.eventually (eventually_le_nhds (show 0<(1/3200000:ℝ) by norm_num)),
    eventually_ge_atTop (12:ℕ)] with N hJ hLL hSmall hN
  intro i hi h S X J δ
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN0 := zero_lt_one.trans_le hN1
  have hX : 1≤X := Real.one_le_rpow hN1 hv.le
  have hp := longInjective_density_pos hN hi
  have hh : 0<h := by unfold h sharedBFLD; exact mul_pos hN0 (pow_pos hp _)
  obtain ⟨hh1,hU,hInv,_,_⟩ := native_moving_stripe_pointwise N hN i hi
  have hEq : Real.sqrt h=Real.sqrt (N:ℝ)*sharedBFLp N i := by unfold h sharedBFLD; rw [Real.sqrt_mul hN0.le,Real.sqrt_sq hp.le]
  have hζ := (sharedBFL_zeta_bound (M:=canonicalBFLM) (γ:=longInjectiveGamma)
    hN hi (by norm_num [canonicalBFLM])).1
  have hδ : 0≤δ := mul_nonneg longInjective_weight_pos.le hζ.le
  have hι : 1/h≤δ := by
    refine hInv.trans ?_
    unfold δ
    rw [hEq,longInjective_delta_exact hN hi]
    apply (le_div_iff₀ (mul_pos (Real.sqrt_pos.2 hN0) hp)).2
    rw [div_mul_cancel₀ _ (mul_ne_zero (Real.sqrt_pos.2 hN0).ne' hp.ne')]
    unfold longInjectivePower
    exact one_le_mul_of_one_le_of_one_le longInjective_weight_one
      (Real.one_le_rpow hN1 longInjective_exponents.1.le)
  have hδU : δ≤W*(N:ℝ)^(-longInjectiveGamma) :=
    mul_le_mul_of_nonneg_left
      (sharedBFL_zeta_bound (M:=canonicalBFLM) (γ:=longInjectiveGamma) hN hi (by norm_num [canonicalBFLM])).2
      longInjective_weight_pos.le
  have hX5 : X^5*δ≤1/3200000 := by
    refine (mul_le_mul_of_nonneg_left hδU (by positivity)).trans ?_
    change ((N:ℝ)^v)^5*(W*(N:ℝ)^(-longInjectiveGamma))≤_
    rw [←Real.rpow_mul_natCast hN0.le]
    rw [show (N:ℝ)^(v*↑(5:ℕ))*(W*(N:ℝ)^(-longInjectiveGamma))=
      W*((N:ℝ)^(v*↑(5:ℕ))*(N:ℝ)^(-longInjectiveGamma)) by ring,←Real.rpow_add hN0]
    change W*((N:ℝ)^(-(longInjectiveGamma-5*v)))≤1/3200000 at hSmall
    rw [show v*↑(5:ℕ)+ -longInjectiveGamma= -(longInjectiveGamma-5*v) by push_cast; ring]
    exact hSmall
  have hD : δ≤X^5*δ := le_mul_of_one_le_left hδ (one_le_pow₀ hX)
  have hJ2 : ((J+1:ℕ):ℝ)≤2*X := by push_cast; linarith only [hJ,hX]
  have hCal : 20000*((J+1:ℕ):ℝ)*X^3*δ≤1 := by
    have hY := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ2 (by norm_num : (0:ℝ)≤20000))
      (show 0≤X^3*δ by positivity)
    have hX34 : X^4*δ≤X^5*δ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX (by norm_num)) hδ
    nlinarith only [hY,hX34,hX5]
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh).le
  have hLog : S≤Real.log (N:ℝ) := by
    have hN3 : (3:ℝ)≤N := by exact_mod_cast (show 3≤N by omega)
    have hArg : 1+2*h≤(N:ℝ)^2 := by nlinarith only [hU,mul_nonneg (show 0≤(N:ℝ)-3 by linarith) (show 0≤(N:ℝ)+1 by linarith)]
    have hL := Real.log_le_log (show 0<1+2*h by positivity) hArg
    rw [Real.log_pow] at hL
    norm_num only [Nat.cast_ofNat] at hL
    unfold S degreeGateNormHorizon
    linarith only [hL]
  have hLX : Real.log (N:ℝ)≤X := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hN1),abs_of_nonneg (Real.rpow_nonneg hN0.le v),one_mul] using hLL
  exact ⟨hh1,hδ,hD.trans (hX5.trans (by norm_num)),hX,hS,hLog,hLog.trans hLX,hι,
    by nlinarith only [hX5],hCal⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
