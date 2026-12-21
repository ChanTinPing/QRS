module

public import TerminalDegreeNativePredictorGridExtension
public import BookPrivateCavitySameMStaticTrueDegreeGateHostTemporalNumbers
@[expose] public section

/-! Explicit feasibility of using the true moving BFL codegree stripe
as the small parameter for the synchronous cavity jet estimates. All
bounds hold simultaneously over every accepted index up to the exact
integer cut. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Filter Finset Asymptotics JSP960.BookPrivateCavity JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

def nativeDegreeMovingStripe (n i : ℕ) : ℝ :=
  bflSignedWeight canonicalBFLM 1 0 * sharedBFLζ n canonicalBFLM canonicalBFLGamma i

theorem native_moving_stripe_pointwise (n : ℕ) (hn : 12≤n) (i : ℕ) (hi : i≤lowerCommonSteps n) :
    let x := (n:ℝ)
    let h := sharedBFLD n i
    let δ := nativeDegreeMovingStripe n i
    let w := bflSignedWeight canonicalBFLM 1 0
    1≤h ∧ h≤x ∧ 1/h≤1/√h ∧ 1/√h≤δ ∧ δ≤w*x^(-canonicalBFLGamma) := by
  intro x h δ w
  have hx1 : 1≤x := by unfold x; exact_mod_cast (show 1≤n by omega)
  have hx : 0<x := zero_lt_one.trans_le hx1
  have hC := wheel_integerCut_corridor hn (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
  have hLo : x^(2*sharedCutEta)≤h := hC.2.2.1
  have hHi : h≤x := hC.2.2.2
  have hL : 1≤h := (Real.one_le_rpow hx1 (by norm_num [sharedCutEta])).trans hLo
  have hh : 0<h := zero_lt_one.trans_le hL
  have hS0 : 0<√h := Real.sqrt_pos.mpr hh
  have hSelf : √h≤h := (Real.sqrt_le_iff).mpr ⟨hh.le,by nlinarith only [hL,sq_nonneg (h-1)]⟩
  have h1 : 1/h≤1/√h := div_le_div_of_nonneg_left (by norm_num) hS0 hSelf
  let κ := 1/(canonicalBFLM:ℝ)-canonicalBFLGamma
  have hw : 1≤w := by unfold w bflSignedWeight; exact one_le_pow₀ (by norm_num : (1:ℝ)≤3)
  have hκ : 0≤κ := by norm_num [κ,canonicalBFLM,canonicalBFLGamma]
  have hA : 1≤w*x^κ := by
    have hi1 := Real.one_le_rpow hx1 hκ
    simpa only [one_mul] using mul_le_mul hw hi1 (by norm_num : (0:ℝ)≤1) (zero_le_one.trans hw)
  have hδ : δ=w*(x^κ/√h) := by
    unfold δ nativeDegreeMovingStripe
    rw [degree_gate_moving_stripe_factor n canonicalBFLM i canonicalBFLGamma (by omega)
      (native_degree_grid_p_pos hn hi)]
  rw [←mul_div_assoc] at hδ
  have hS : x^sharedCutEta≤√h := by
    apply (Real.le_sqrt (Real.rpow_nonneg hx.le _) hh.le).mpr
    rw [←Real.rpow_mul_natCast hx.le,show sharedCutEta*(2:ℕ)=2*sharedCutEta by push_cast; ring]
    exact hLo
  have hδL : 1/√h≤δ := by rw [hδ]; exact div_le_div_of_nonneg_right hA hS0.le
  have hδU : δ≤w*x^(-canonicalBFLGamma) := by
    rw [hδ]
    refine (div_le_div_of_nonneg_left (mul_nonneg (zero_le_one.trans hw) (Real.rpow_nonneg hx.le _))
      (Real.rpow_pos_of_pos hx _) hS).trans_eq ?_
    rw [mul_div_assoc,←Real.rpow_sub hx,show κ-sharedCutEta= -canonicalBFLGamma by
      norm_num [κ,sharedCutEta,canonicalBFLM,canonicalBFLGamma]]
  exact ⟨hL,hHi,h1,hδL,hδU⟩

set_option maxHeartbeats 4100000 in
theorem native_moving_stripe_uniform_small (v c ε : ℝ) (K : ℕ) (hc : 0≤c) (hε : 0<ε)
    (hK : v*(K:ℝ)<canonicalBFLGamma) :
    ∀ᶠ n : ℕ in atTop,∀ i≤lowerCommonSteps n,
      let X := (n:ℝ)^v
      let h := sharedBFLD n i
      let δ := nativeDegreeMovingStripe n i
      c*X^K*(δ+1/√h)≤ε := by
  let w := bflSignedWeight canonicalBFLM 1 0
  let β := canonicalBFLGamma-v*(K:ℝ)
  have hβ : 0<β := sub_pos.mpr hK
  have hcast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLimit := ((tendsto_rpow_neg_atTop hβ).comp hcast).const_mul (2*c*w)
  rw [mul_zero] at hLimit
  filter_upwards [hLimit.eventually (eventually_le_nhds hε),eventually_ge_atTop (12:ℕ)] with n hEvt hn
  intro i hi X h δ
  let x := (n:ℝ)
  have hx : 0<x := by unfold x; exact_mod_cast (show 0<n by omega)
  have hX : 0≤X := Real.rpow_nonneg hx.le _
  obtain ⟨_,_,_,hδL,hδU⟩ := native_moving_stripe_pointwise n hn i hi
  have hb : δ+1/√h≤2*(w*x^(-canonicalBFLGamma)) := by
    have hu : δ≤w*x^(-canonicalBFLGamma) := hδU
    have hl : 1/√h≤δ := hδL
    linarith only [hu,hl]
  have hEq : c*X^K*(2*(w*x^(-canonicalBFLGamma)))=(2*c*w)*x^(-β) := by
    unfold X
    rw [←Real.rpow_mul_natCast hx.le,show -β=v*(K:ℝ)+(-canonicalBFLGamma) by unfold β; ring,
      Real.rpow_add hx]
    ring
  have h := (mul_le_mul_of_nonneg_left hb (mul_nonneg hc (pow_nonneg hX _))).trans_eq hEq
  exact h.trans hEvt

set_option maxHeartbeats 4200000 in
theorem native_moving_stripe_jet_feasible (v : ℝ) (hv : 0<v) (hκ : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ i≤lowerCommonSteps n,
      let X := (n:ℝ)^v
      let h := sharedBFLD n i
      let δ := nativeDegreeMovingStripe n i
      1≤h ∧ 1≤X ∧ 1/h≤δ ∧ 1/√h≤δ ∧ δ≤1 ∧ degreeGateNormHorizon h≤X ∧
      2200*X^3*δ≤1 ∧ 3200*X^2*(1000*X^3*δ)≤1 ∧ 6*X^2*δ+177*X^5/h≤1/2 := by
  have hΓ : 0<canonicalBFLGamma := by norm_num [canonicalBFLGamma,canonicalBFLM]
  have hv5 : v*(5:ℕ)<canonicalBFLGamma := by push_cast; linarith only [hκ,hΓ]
  have hs := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop hv).bound (show 0<(1:ℝ) by norm_num))
  filter_upwards [native_moving_stripe_uniform_small v 3200000 1 5 (by norm_num) (by norm_num) hv5,
    hs,eventually_ge_atTop (12:ℕ)] with n hSmall hLog hn
  intro i hi X h δ
  let x := (n:ℝ)
  have hx12 : 12≤x := by unfold x; exact_mod_cast hn
  have hx1 : 1≤x := by linarith only [hx12]
  have hx0 : 0<x := by linarith only [hx12]
  have hX1 : 1≤X := Real.one_le_rpow hx1 hv.le
  have hX0 : 0<X := zero_lt_one.trans_le hX1
  obtain ⟨hh,hHi,hInv,hSqrt,_⟩ := native_moving_stripe_pointwise n hn i hi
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

#print axioms native_moving_stripe_pointwise
#print axioms native_moving_stripe_jet_feasible
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

