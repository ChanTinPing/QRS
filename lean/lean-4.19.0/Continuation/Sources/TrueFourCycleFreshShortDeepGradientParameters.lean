module

public import TrueFourCycleFreshShortDeepNominalGradient
public import TerminalDegreeNativeMovingStripeFeasible
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Asymptotics Finset JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Topology Classical
noncomputable section

theorem off_fresh_short_deep_gradient_parameters {v : ℝ} (hv : 0<v) (hv5 : 5*v<offDeepGamma) :
    ∀ᶠ N : ℕ in atTop,∀ i≤actualCut offDeepEta N,
    let h := sharedBFLD N i
    let ζ := bflSignedWeight offDeepM 1 0*sharedBFLζ N offDeepM offDeepGamma i
    let X := (N:ℝ)^v
    1≤X ∧ degreeGateNormHorizon h≤X ∧ 1≤h ∧ 1/h≤ζ ∧
      ζ≤1 ∧ ζ+1/h≤1/4 ∧ 3200*X^2*(1000*X^3*ζ)≤1 := by
  let W := bflSignedWeight offDeepM 1 0
  have hW : 1≤W := by unfold W bflSignedWeight; exact one_le_pow₀ (by norm_num)
  have hW0 : 0≤W := zero_le_one.trans hW
  have hΓ : 0<offDeepGamma := by norm_num [offDeepGamma]
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hz := ((tendsto_rpow_neg_atTop hΓ).comp hCast).const_mul W
  have hz' := ((tendsto_rpow_neg_atTop (sub_pos.mpr hv5)).comp hCast).const_mul (3200000*W)
  rw [mul_zero] at hz hz'
  have hLog := (isLittleO_log_rpow_atTop hv).bound (show 0<(1:ℝ) by norm_num)
  filter_upwards [hz.eventually_le_const (show (0:ℝ)<1/8 by norm_num),
    hz'.eventually_le_const (show (0:ℝ)<1 by norm_num),hCast.eventually hLog,
    eventually_ge_atTop (12:ℕ)] with N hZ hZ' hLogN hN
  intro i hi h ζ X
  have hN12 : 12≤(N:ℝ) := by exact_mod_cast hN
  have hN1 : 1≤(N:ℝ) := by linarith
  have hN0 : 0<(N:ℝ) := by linarith
  have hEta : 0≤offDeepEta := by norm_num [offDeepEta]
  have hThin : offDeepEta≤1/2 := by norm_num [offDeepEta]
  have hMcut : 1/(offDeepM:ℝ)≤offDeepEta := by norm_num [offDeepM,offDeepEta]
  obtain ⟨_,_,hLo,hUp⟩ := wheel_integerCut_corridor hN hEta hThin i hi
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose] at hEq
  rw [←hEq] at hLo hUp
  have hh : 1≤h := (Real.one_le_rpow hN1 (by positivity)).trans hLo
  have hh0 : 0<h := by linarith
  have hp : 0<sharedBFLp N i := (Real.rpow_pos_of_pos hN0 _).trans_le
    (portableBFL_density_ceil hN hi hEta hThin hMcut)
  have hζU : ζ≤W*(N:ℝ)^(-offDeepGamma) :=
    mul_le_mul_of_nonneg_left (portableBFL_zeta_bound (γ:=offDeepGamma)
      hN hi hEta hThin hMcut).2 hW0
  have hζ8 : ζ≤1/8 := hζU.trans hZ
  have hFd : ζ = W*((N:ℝ)^(1/(offDeepM:ℝ)-offDeepGamma)/Real.sqrt h) := by
    unfold ζ
    rw [degree_gate_moving_stripe_factor N offDeepM i offDeepGamma
      (by omega : 0 < N) hp]
  have hσσ : 0≤1/(offDeepM:ℝ)-offDeepGamma := by norm_num [offDeepM,offDeepGamma]
  have hZL : 1/Real.sqrt h≤ζ := by
    rw [hFd,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    simpa only [one_mul] using mul_le_mul hW (Real.one_le_rpow hN1 hσσ) (by norm_num : 0≤(1:ℝ)) hW0
  have hSh : Real.sqrt h≤h :=
    (Real.sqrt_le_iff).mpr ⟨hh0.le,by nlinarith only [hh,sq_nonneg (h-1)]⟩
  have hInv : 1/h≤ζ := (div_le_div_of_nonneg_left (by norm_num)
    (Real.sqrt_pos.2 hh0) hSh).trans hZL
  have hZsmall : 3200*X^2*(1000*X^3*ζ)≤1 := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hζU (by positivity : 0≤1000*X^3)) (by positivity)).trans ?_
    have hPow : X^2*X^3*(N:ℝ)^(-offDeepGamma)=(N:ℝ)^(-(offDeepGamma-5*v)) := by
      rw [←pow_add]
      change ((N:ℝ)^v)^(5:ℕ)*(N:ℝ)^(-offDeepGamma)=_
      rw [←Real.rpow_mul_natCast hN0.le,←Real.rpow_add hN0]
      congr 1
      push_cast
      ring
    rw [show 3200*X^2*(1000*X^3*(W*(N:ℝ)^(-offDeepGamma))) =
      (3200000*W)*(X^2*X^3*(N:ℝ)^(-offDeepGamma)) by ring,hPow]
    exact hZ'
  have hSX : degreeGateNormHorizon h≤X := by
    have hNA : 1+2*h≤(N:ℝ)^2 := by nlinarith only [hUp,hN12,sq_nonneg ((N:ℝ)-3)]
    have hLL := Real.log_le_log (by positivity : 0<1+2*h) hNA
    rw [Real.log_pow] at hLL
    norm_num at hLL
    have hLim : Real.log (N:ℝ)≤X := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hN1),
        abs_of_nonneg (Real.rpow_nonneg hN0.le v),one_mul] using hLogN
    change Real.log (1+2*h)/2≤X
    linarith only [hLL,hLim]
  exact ⟨Real.one_le_rpow hN1 hv.le,hSX,hh,hInv,by linarith only [hζ8],
    by linarith only [hInv,hζ8],hZsmall⟩

/-- No free numerical budget remains; all true probability inputs
are carried by the same actual enhanced prefix gate. -/
theorem off_fresh_short_native_nominal_gradient_fixed {v : ℝ}
    (hv : 0<v) (hv5 : 5*v<offDeepGamma) :
    ∀ᶠ N : ℕ in atTop,∀ i G,offDeepWheelGood N i G →
      ∀ base : Offer, ∀ x y : Fin N,
        |signedGradient (signedCenter (nativePrefixGradientField N G base)
            (nativeDegreeScale N/(N:ℝ))) x y|≤
          (12^4*28040*bflSignedWeight offDeepM 1 0)*
          Real.sqrt (N:ℝ)*(N:ℝ)^(3*v+offFreshShortSigma)/
          Real.sqrt (sharedBFLD N i) := by
  filter_upwards [off_fresh_short_deep_nominal_gradient hv,
    off_fresh_short_deep_gradient_parameters hv hv5,eventually_ge_atTop (12:ℕ)]
    with N hGrad hNum hN
  intro i G hG base x y
  let h := sharedBFLD N i
  let ζ := bflSignedWeight offDeepM 1 0*sharedBFLζ N offDeepM offDeepGamma i
  let X := (N:ℝ)^v
  have hi := hG.1.2.1
  obtain ⟨hX,hS,hh,hInv,hζ1,hζ2,hSmall⟩ := hNum i hi
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp : 0<sharedBFLp N i := (Real.rpow_pos_of_pos hN0 _).trans_le
    (portableBFL_density_ceil (M:=offDeepM) hN hi (by norm_num [offDeepEta]) (by norm_num [offDeepEta])
      (by norm_num [offDeepEta,offDeepM]))
  refine (hGrad i G hG X ζ hX hS le_rfl hζ1 le_rfl hInv hSmall hh hζ2 base x y).trans_eq ?_
  have hζ : ζ = bflSignedWeight offDeepM 1 0*((N:ℝ)^offFreshShortSigma/Real.sqrt h) := by
    unfold ζ offFreshShortSigma
    rw [degree_gate_moving_stripe_factor N offDeepM i offDeepGamma
      (by omega : 0 < N) hp]
  rw [hζ]
  have hPow : X^3*(N:ℝ)^offFreshShortSigma=(N:ℝ)^(3*v+offFreshShortSigma) := by
    unfold X
    rw [←Real.rpow_mul_natCast hN0.le,←Real.rpow_add hN0]
    congr 1
    push_cast
    ring
  rw [←hPow]
  ring

end
end JSP960.TrueFourCycle
