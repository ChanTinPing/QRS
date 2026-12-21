module

public import TrueFourCycleSameMOrdinaryQuarterPrivateAbsolute
public import BookPrivateCavitySameMStaticTrueDegreeGateHostTrueScale
@[expose] public section

/-! Source only. The actual private quarter score differs in absolute value from the nominal raw adjacency score. -/
namespace JSP960.TrueFourCycle
open Real Finset Filter Asymptotics JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalDegreeAdaptive
open scoped Classical Topology BigOperators
noncomputable section

theorem eventually_ordinary_quarter_private_absolute {a v : ℝ} (ha : 0<a)
    (ha' : a/4≤2*sharedCutEta) (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ G,ordinaryThickGood n r a (actualCut (1/4:ℝ) n) G →
      ∀ base : Offer,
        |ordinaryPrivateC4 n base (ordinaryNominalCenter n) G-
          ordinaryThickRawScore n (actualCut (1/4:ℝ) n) G|≤16384*(n:ℝ)^(7/5:ℝ) := by
  let X := bflSignedWeight canonicalBFLM 1 0
  let α := 3*v+1/(canonicalBFLM:ℝ)-canonicalBFLGamma
  let β := longInjectiveSlack+1/10000
  have hα : 0≤α := by
    dsimp [α]
    have H : canonicalBFLGamma<1/(canonicalBFLM:ℝ) := by norm_num [canonicalBFLGamma,canonicalBFLM]
    linarith only [H,hv]
  have hα' : α<(1/1000:ℝ) := by
    dsimp [α]
    norm_num [canonicalBFLGamma,canonicalBFLM] at hv' ⊢
    linarith
  have hβ : 0≤β := by unfold β; linarith only [longInjective_exponents.1]
  have hβ' : β<(1/1000:ℝ) := by
    norm_num [β,longInjectiveSlack,longInjectiveGradGain,terminalUniformDegreeExponent,
      terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hLog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1:ℝ)
  have hLogp := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/10000 by norm_num)).bound (show (0:ℝ)<1 by norm_num))
  filter_upwards [eventually_ordinary_private_supported_calibration ha ha' hv hv',
    degree_gate_true_prefix_scale ha,eventual_const_rpow_absorption (c:=1000*X+1) hα',
    eventual_const_rpow_absorption (c:=384*X+2) hβ',hLog,hLogp,eventually_ge_atTop (12:ℕ)]
    with n hCal hScale hAbsA hAbsB hLog hLogp hn
  change 1≤Real.log (n:ℝ) at hLog
  intro r G hGood base
  let i := actualCut (1/4:ℝ) n
  let h := sharedBFLD n i
  let k := √h
  let p := sharedBFLp n i
  let P := (n:ℝ)^(1/1000:ℝ)
  have hN : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hN0 : (0:ℝ)<n := zero_lt_one.trans_le hN
  have hI : i≤lowerCommonSteps n := ordinary_quarter_cut_le_shared n (by omega)
  have hp : 0<p := native_degree_grid_p_pos hn hI
  have hp1 : p≤1 := longInjective_p_le_one hn
  have hh : 1≤h := (native_moving_stripe_pointwise n hn i hI).1
  have hk : 1≤k := (Real.le_sqrt (by norm_num) (zero_le_one.trans hh)).mpr (by simpa only [one_pow] using hh)
  have hk2 : k^2=h := Real.sq_sqrt (zero_le_one.trans hh)
  have hP : 1≤P := Real.one_le_rpow hN (by norm_num)
  have hPL : ordinaryPrivateCalibrationLoss n v≤P := by
    unfold ordinaryPrivateCalibrationLoss
    change 1000*X*(n:ℝ)^α+1≤P
    have hOne : 1≤(n:ℝ)^α := Real.one_le_rpow hN hα
    calc
      _ ≤ 1000*X*(n:ℝ)^α+(n:ℝ)^α := add_le_add_left hOne _
      _ = (1000*X+1)*(n:ℝ)^α := by ring
      _ ≤ _ := hAbsA
  have hK : P≤k := by
    have hK' : (n:ℝ)^(1/4:ℝ)≤k := by
      have H := ordinary_quarter_density_floor hn
      have H2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) H 2) hN0.le
      apply (Real.le_sqrt (Real.rpow_nonneg hN0.le _) (zero_le_one.trans hh)).mpr
      change _≤(n:ℝ)*p^2
      refine le_trans ?_ H2
      rw [←Real.rpow_mul_natCast hN0.le,←Real.rpow_mul_natCast hN0.le]
      apply le_of_eq
      calc
        _ = (n:ℝ)^((1:ℝ)/2) := by congr 1; norm_num
        _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-(1/4:ℝ)*(2:ℕ)) := by
          rw [←Real.rpow_add hN0]
          congr 1
          norm_num
        _ = _ := by rw [Real.rpow_one]
    exact (Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (1/1000:ℝ)≤1/4)).trans hK'
  have hKL : longInjectiveDelta n i*h=X*(n:ℝ)^longInjectiveSlack*k := by
    have hK2 : k=√(n:ℝ)*p := by
      unfold k h sharedBFLD
      rw [Real.sqrt_mul hN0.le,Real.sqrt_sq hp.le]
    rw [longInjective_delta_exact hn hI,←hK2,←hk2]
    unfold longInjectivePower X
    field_simp [show k≠0 by linarith]
    ring
  have hOff : 384*longInjectiveDelta n i*Real.log (n:ℝ)*h+2*p≤P*k := by
    have H := hLogp
    rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_nonneg (zero_le_one.trans hLog),
      abs_of_nonneg (Real.rpow_nonneg hN0.le _)] at H
    have hX0 : 0≤X := by
      unfold X bflSignedWeight
      exact pow_nonneg (by norm_num : (0:ℝ)≤3) _
    have hMul := mul_le_mul_of_nonneg_left H
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤384) hX0) (Real.rpow_nonneg hN0.le longInjectiveSlack))
    have hOne : 1≤(n:ℝ)^β := Real.one_le_rpow hN hβ
    have hPaid : 384*X*(n:ℝ)^longInjectiveSlack*Real.log (n:ℝ)+2≤P := by
      calc
        _ ≤ 384*X*(n:ℝ)^longInjectiveSlack*(n:ℝ)^(1/10000:ℝ)+2*(n:ℝ)^β :=
          add_le_add hMul (by linarith only [hOne])
        _ = (384*X+2)*(n:ℝ)^β := by unfold β; rw [mul_assoc,←Real.rpow_add hN0]; ring
        _ ≤ _ := hAbsB
    calc
      _ = 384*(longInjectiveDelta n i*h)*Real.log (n:ℝ)+2*p := by ring
      _ ≤ (384*X*(n:ℝ)^longInjectiveSlack*Real.log (n:ℝ)+2)*k := by
        rw [hKL]
        nlinarith only [hp1,hk]
      _ ≤ _ := mul_le_mul_of_nonneg_right hPaid (zero_le_one.trans hk)
  have hRows (u : Fin n) : (∑ w,prefixAdjacency G u w)≤3*((n:ℝ)*p) := by
    obtain ⟨hNo,_,hLabels⟩ := complete_accepted_geometry hGood.1.1.1.1.2.1
    rw [prefixAdjacency_row G hNo (fun e he=>(hLabels e he).1) (fun e he=>(hLabels e he).2) u,
      ←degree_gate_inventory_card_eq_degree G hNo]
    have H := (hScale r i G hGood.1).2.2.2 u
    simpa [degreeAuxMass,p,sharedBFLp,bflNoiseDensity,mul_assoc] using H
  obtain ⟨hPos,hR4,hES⟩ := hCal r i G hGood.1 base
  have hES' (u w : Fin n) :
      |nativePrefixGradientField n G base u w/(ordinaryNominalCenter n/p)-prefixAdjacency G u w|≤
        (P/k)*prefixAdjacency G u w :=
    (hES u w).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hPL (zero_le_one.trans hk))
      (by unfold prefixAdjacency; split <;> norm_num))
  have H := ordinary_private_quarter_absolute_from_supported_gram n r hn a G base P hP hLog hGood hPos hR4 hES' hK hRows hOff
  have hpw : P^3*(n:ℝ)^(11/8:ℝ)≤(n:ℝ)^(7/5:ℝ) := by
    unfold P
    rw [←Real.rpow_mul_natCast hN0.le,←Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  linarith only [H,mul_le_mul_of_nonneg_left hpw (by norm_num : (0:ℝ)≤16384)]

#print axioms eventually_ordinary_quarter_private_absolute
end
end JSP960.TrueFourCycle
