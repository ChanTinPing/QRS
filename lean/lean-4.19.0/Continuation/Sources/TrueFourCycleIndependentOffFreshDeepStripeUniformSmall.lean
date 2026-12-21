module

public import TrueFourCycleIndependentOffFreshDeepStripePointwise
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalDegreeAdaptive
open Real Filter Finset Asymptotics JSP960.BookPrivateCavity JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Topology
noncomputable section

def offFreshDeepUniformExponent : ℝ := offDeepEta-(1/(offDeepM:ℝ)-offDeepGamma)

set_option maxHeartbeats 4100000 in
theorem off_fresh_deep_stripe_uniform_small (v c ε : ℝ) (K : ℕ) (hc : 0≤c) (hε : 0<ε)
    (hK : v*(K:ℝ)<offFreshDeepUniformExponent) :
    ∀ᶠ n : ℕ in atTop,∀ i≤actualCut offDeepEta n,
      let X := (n:ℝ)^v
      let h := sharedBFLD n i
      let δ := offFreshDeepMovingStripe n i
      c*X^K*(δ+1/√h)≤ε := by
  let w := bflSignedWeight offDeepM 1 0
  let β := offFreshDeepUniformExponent-v*(K:ℝ)
  have hβ : 0<β := sub_pos.mpr hK
  have hcast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLimit := ((tendsto_rpow_neg_atTop hβ).comp hcast).const_mul (2*c*w)
  rw [mul_zero] at hLimit
  filter_upwards [hLimit.eventually (eventually_le_nhds hε),eventually_ge_atTop (12:ℕ)] with n hEvt hn
  intro i hi X h δ
  let x := (n:ℝ)
  have hx : 0<x := by unfold x; exact_mod_cast (show 0<n by omega)
  have hX : 0≤X := Real.rpow_nonneg hx.le _
  obtain ⟨_,_,_,hδL,_,hδU⟩ := off_fresh_deep_stripe_pointwise n hn i hi
  have hb : δ+1/√h≤2*(w*x^(-offFreshDeepUniformExponent)) := by
    have hu : δ≤w*x^(-offFreshDeepUniformExponent) := by
      have he : -offFreshDeepUniformExponent=1/(offDeepM:ℝ)-offDeepGamma-offDeepEta := by
        unfold offFreshDeepUniformExponent
        ring
      rw [he]
      exact hδU
    have hl : 1/√h≤δ := hδL
    linarith only [hu,hl]
  have hEq : c*X^K*(2*(w*x^(-offFreshDeepUniformExponent)))=(2*c*w)*x^(-β) := by
    unfold X
    rw [←Real.rpow_mul_natCast hx.le,show -β=v*(K:ℝ)+(-offFreshDeepUniformExponent) by unfold β; ring,
      Real.rpow_add hx]
    ring
  have h := (mul_le_mul_of_nonneg_left hb (mul_nonneg hc (pow_nonneg hX _))).trans_eq hEq
  exact h.trans hEvt

set_option maxHeartbeats 4200000 in
theorem off_fresh_deep_stripe_jet_feasible (v : ℝ) (hv : 0<v) (hκ : v≤offFreshDeepUniformExponent/10000) :
    ∀ᶠ n : ℕ in atTop,∀ i≤actualCut offDeepEta n,
      let X := (n:ℝ)^v
      let h := sharedBFLD n i
      let δ := offFreshDeepMovingStripe n i
      1≤h ∧ 1≤X ∧ 1/h≤δ ∧ 1/√h≤δ ∧ δ≤1 ∧ degreeGateNormHorizon h≤X ∧
      2200*X^3*δ≤1 ∧ 3200*X^2*(1000*X^3*δ)≤1 ∧ 6*X^2*δ+177*X^5/h≤1/2 := by
  have hΓ : 0<offFreshDeepUniformExponent := by norm_num [offFreshDeepUniformExponent,offDeepEta,offDeepM,offDeepGamma]
  have hv5 : v*(5:ℕ)<offFreshDeepUniformExponent := by push_cast; linarith only [hκ,hΓ]
  have hs := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop hv).bound (show 0<(1:ℝ) by norm_num))
  filter_upwards [off_fresh_deep_stripe_uniform_small v 3200000 1 5 (by norm_num) (by norm_num) hv5,
    hs,eventually_ge_atTop (12:ℕ)] with n hSmall hLog hn
  intro i hi X h δ
  let x := (n:ℝ)
  have hx12 : 12≤x := by unfold x; exact_mod_cast hn
  have hx1 : 1≤x := by linarith only [hx12]
  have hx0 : 0<x := by linarith only [hx12]
  have hX1 : 1≤X := Real.one_le_rpow hx1 hv.le
  have hX0 : 0<X := zero_lt_one.trans_le hX1
  obtain ⟨hh,hHi,hInv,hSqrt,_,_⟩ := off_fresh_deep_stripe_pointwise n hn i hi
  have hh' : 1≤h := hh
  have hX2 : (1:ℝ)≤X^2 := one_le_pow₀ hX1
  have hX3 : (1:ℝ)≤X^3 := one_le_pow₀ hX1
  have hX5 : (1:ℝ)≤X^5 := one_le_pow₀ hX1
  have hδ0 : 0≤δ := (show (0:ℝ)≤1/√h by positivity).trans hSqrt
  have hB := hSmall i hi
  change 3200000*X^5*(δ+1/√h)≤1 at hB
  have hB' : 3200000*X^5*δ≤1 := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (show (0:ℝ)≤1/√h by positivity)) (by positivity)).trans hB
  have hS : degreeGateNormHorizon h≤X := by
    have hL : degreeGateNormHorizon h≤Real.log x :=
      normalizedFinalTime_le_log (by linarith only [hx12]) (zero_lt_one.trans_le hh') hHi
    change ‖Real.log x‖≤1*‖X‖ at hLog
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx1),Real.norm_eq_abs,
      abs_of_pos hX0,one_mul] at hLog
    exact hL.trans hLog
  have hCoef : 1≤3200000*X^5 := by linarith only [hX5]
  have hd1 : δ≤1 := (show δ≤3200000*X^5*δ from
    le_mul_of_one_le_left hδ0 hCoef).trans hB'
  have h32 : 3200*X^2*(1000*X^3*δ)≤1 := by
    convert hB' using 1
    ring
  have h3 : X^3≤X^5 := pow_le_pow_right₀ hX1 (by norm_num)
  have h2 : X^2≤X^5 := pow_le_pow_right₀ hX1 (by norm_num)
  have h22 : 2200*X^3*δ≤1 := by
    refine le_trans ?_ hB'
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left h3 (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) hδ0
  have hiδ : 1/h≤δ := hInv.trans hSqrt
  have h44 : 6*X^2*δ+177*X^5/h≤1/2 := by
    have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (show (0:ℝ)≤6 by norm_num)) hδ0
    have hB₂ := mul_le_mul_of_nonneg_left hiδ (show 0≤177*X^5 by positivity)
    rw [mul_one_div] at hB₂
    linarith only [hA,hB₂,hB',mul_nonneg (zero_le_one.trans hX5) hδ0]
  exact ⟨hh',hX1,hiδ,hSqrt,hd1,hS,h22,h32,h44⟩

#print axioms off_fresh_deep_stripe_uniform_small
#print axioms off_fresh_deep_stripe_jet_feasible
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
