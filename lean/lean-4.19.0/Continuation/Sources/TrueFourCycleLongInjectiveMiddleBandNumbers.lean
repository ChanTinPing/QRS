module

public import TrueFourCycleLongInjectiveDegreeNumbers
public import TrueFourCycleLongInjectiveFiniteDepth
public import TerminalDegreeNativeMovingStripeFeasible
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Real Asymptotics JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.RemovalTerminalLaw
open scoped Topology
noncomputable section

theorem longInjective_inverseDensity_le_delta (n i : ℕ) (hn : 12≤n)
    (hi : i≤sharedBFLH n) (hh : 1≤sharedBFLD n i) :
    1/sharedBFLD n i≤longInjectiveDelta n i := by
  let h := sharedBFLD n i
  let x := (n:ℝ)
  have hx : (1:ℝ)≤x := by unfold x; exact_mod_cast (show 1≤n by omega)
  have hp := longInjective_density_pos hn hi
  have hhS : Real.sqrt h=Real.sqrt x*sharedBFLp n i := by
    unfold h sharedBFLD
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hp.le]
  have hP : 1≤longInjectivePower n := one_le_mul_of_one_le_of_one_le
    longInjective_weight_one (Real.one_le_rpow hx longInjective_exponents.1.le)
  have hS : 1≤Real.sqrt h := Real.one_le_sqrt.mpr hh
  have hS' : Real.sqrt h≤h := by
    have q := Real.sq_sqrt (show 0≤h by linarith)
    nlinarith only [q,hS,mul_nonneg (sub_nonneg.mpr hS) (Real.sqrt_nonneg h)]
  rw [longInjective_delta_exact hn hi,←hhS]
  exact (div_le_div_of_nonneg_left (by norm_num) (lt_of_lt_of_le zero_lt_one hS) hS').trans
    (div_le_div_of_nonneg_right hP (Real.sqrt_nonneg h))

theorem eventually_longInjective_middle_scalar_window {v : ℝ}
    (hv : 0<v) (hSmallV : 5*v<longInjectiveGamma) :
    ∀ᶠ n : ℕ in atTop,∀ i≤sharedBFLH n,
      let h := sharedBFLD n i
      let R := degreeGateNormHorizon h
      let δ := longInjectiveDelta n i
      let X := (n:ℝ)^v
      1≤h ∧ h≤(n:ℝ) ∧ 1≤X ∧ R≤X ∧ 0<δ ∧ δ≤1/100 ∧
      1/h≤δ ∧ 3200*X^2*(1000*X^3*δ)≤1 := by
  let W := bflSignedWeight canonicalBFLM 1 0
  have hΓ := longInjective_exponents.2.2.1
  have hL := (isLittleO_log_rpow_atTop hv).bound (show 0<(1:ℝ) by norm_num)
  have hD := ((tendsto_rpow_neg_atTop hΓ).comp tendsto_natCast_atTop_atTop).const_mul W
  rw [mul_zero] at hD
  have hG : 0<longInjectiveGamma-5*v := by linarith
  have hSmall := ((tendsto_rpow_neg_atTop hG).comp tendsto_natCast_atTop_atTop).const_mul
    (3200000*W)
  rw [mul_zero] at hSmall
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hL,
    hD.eventually (eventually_le_nhds (show 0<(1/100:ℝ) by norm_num)),
    hSmall.eventually (eventually_le_nhds (show 0<(1:ℝ) by norm_num)),
    eventually_ge_atTop (12:ℕ)] with n hLog hDel hBal hn
  intro i hi h R δ X
  let x := (n:ℝ)
  have hx1 : 1≤x := by unfold x; exact_mod_cast (show 1≤n by omega)
  have hx : 0<x := zero_lt_one.trans_le hx1
  obtain ⟨hh,hhN,_,_,_⟩ := native_moving_stripe_pointwise n hn i hi
  have hX : 1≤X := Real.one_le_rpow hx1 hv.le
  have hNX : 3≤x := by unfold x; exact_mod_cast (show 3≤n by omega)
  have hLogX : Real.log x≤X := by
    change ‖Real.log x‖ ≤ 1 * ‖x^v‖ at hLog
    simpa only [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (Real.rpow_nonneg hx.le v)] using hLog
  have hR : R≤X := by
    have H := Real.log_le_log (show 0<1+2*h by linarith)
      (show 1+2*h≤x^2 by nlinarith [mul_nonneg hx.le (show 0≤x-3 by linarith)])
    rw [Real.log_pow] at H
    norm_num at H
    unfold R degreeGateNormHorizon
    linarith only [H,hLogX]
  obtain ⟨hζ,hζU⟩ := sharedBFL_zeta_bound (M:=canonicalBFLM) (γ:=longInjectiveGamma)
    hn hi (by norm_num [canonicalBFLM])
  have hd0 : 0<δ := mul_pos longInjective_weight_pos hζ
  have hdU : δ≤W*x^(-longInjectiveGamma) := mul_le_mul_of_nonneg_left hζU longInjective_weight_pos.le
  refine ⟨hh,hhN,hX,hR,hd0,hdU.trans hDel,longInjective_inverseDensity_le_delta n i hn hi hh,?_⟩
  calc
    _ ≤ 3200*X^2*(1000*X^3*(W*x^(-longInjectiveGamma))) := by gcongr
    _ = (3200000*W)*x^(-(longInjectiveGamma-5*v)) := by
      unfold X
      calc
        _ = (3200000*W)*((x^v)^5*x^(-longInjectiveGamma)) := by ring
        _ = _ := by
          rw [←Real.rpow_natCast,←Real.rpow_mul hx.le,←Real.rpow_add hx]
          congr 2
          push_cast
          ring
    _ ≤ _ := hBal

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
