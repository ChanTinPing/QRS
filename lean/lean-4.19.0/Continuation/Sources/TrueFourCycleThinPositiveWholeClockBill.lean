module

public import TrueFourCycleThinPositiveCardSchedule
public import TrueFourCycleIndependentOffNativeTrueLongRootForkWholeClockBill
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology
noncomputable section

theorem off_thin_log_polynomial_under_power (C : ℝ) (m : ℕ) (a : ℝ)
    (_hC : 0≤C) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop,C*(1+Real.log (N:ℝ))^m≤(N:ℝ)^a := by
  let e := a/(2*((m:ℝ)+1))
  have he : 0<e := by unfold e; positivity
  have hMap : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hMap.eventually ((isLittleO_log_rpow_atTop he).bound
    (show 0<(1/2:ℝ) by norm_num)),
    ((tendsto_rpow_atTop he).comp hMap).eventually_ge_atTop (2:ℝ),
    ((tendsto_rpow_atTop (show 0<a/2 by positivity)).comp hMap).eventually_ge_atTop C,
    eventually_ge_atTop (1:ℕ)] with N hLog hTwo hAbs hn
  have hN : (1:ℝ)≤N := by exact_mod_cast hn
  have hN0 : (0:ℝ)<N := zero_lt_one.trans_le hN
  have hL := Real.log_nonneg hN
  have hLog' : Real.log (N:ℝ)≤(1/2:ℝ)*(N:ℝ)^e := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hL,abs_of_nonneg (Real.rpow_nonneg hN0.le _)] using hLog
  change (2:ℝ)≤(N:ℝ)^e at hTwo
  have hPow : (1+Real.log (N:ℝ))^m≤(N:ℝ)^(a/2) := by
    refine (pow_le_pow_left₀ (by linarith : 0≤1+Real.log (N:ℝ))
      (show 1+Real.log (N:ℝ)≤(N:ℝ)^e by linarith only [hLog',hTwo]) m).trans ?_
    rw [←Real.rpow_mul_natCast hN0.le]
    apply Real.rpow_le_rpow_of_exponent_le hN
    unfold e
    have hd : 0<2*((m:ℝ)+1) := by positivity
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hd).mpr (by nlinarith only [ha])
  calc
    _ ≤ (N:ℝ)^(a/2)*(N:ℝ)^(a/2) := mul_le_mul hAbs hPow (by positivity) (by positivity)
    _ = _ := by rw [←Real.rpow_add hN0]; congr 1; ring

theorem off_thin_positive_fresh_clock_bill (q L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤sharedBFLH N,
      let J := longInjectiveMiddleLogCut N 10
      let h := sharedBFLD N i
      let S := degreeGateNormHorizon h
      let ε := offThinPositiveGeometryError N i q
      let η := 20000*((J+1:ℕ):ℝ)*((N:ℝ)^offLongRootV)^3*longInjectiveDelta N i
      offThinPositiveTrunkError N i≤1 ∧ offThinPositiveRimError N i q≤1 ∧
      offThinPositiveTipError N i≤1 ∧ 0≤ε ∧
      offThinPositiveRetainedClockBound S J L+(ε+η*(1+ε))*(S*Real.exp (2*S))≤
        13*(N:ℝ)^(longInjectiveGradGain/2)*Real.sqrt h := by
  let b := longInjectiveGradGain
  let v := offLongRootV
  have hb : 0<b := by norm_num [b,longInjectiveGradGain,
    terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hv : 0<v := by unfold v offLongRootV; positivity
  have hγ : 4*v<longInjectiveGamma := by
    norm_num [v,offLongRootV,longInjectiveGradGain,longInjectiveGamma,longInjectiveEta,
      longInjectiveSlack,terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hGain : longInjectiveSlack+4*v<3*b/8 := by
    unfold b v offLongRootV longInjectiveSlack
    have := longInjective_exponents.1
    unfold longInjectiveSlack at this
    linarith
  have hbη : 3*b/8<sharedCutEta := by
    norm_num [b,longInjectiveGradGain,terminalUniformDegreeExponent,terminalUniformDegreeA,
      canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  filter_upwards [off_long_root_actual_clock_numbers,
    eventually_longInjective_common_window_bill q 11 v (by norm_num) hv hγ hGain,
    off_thin_log_polynomial_under_power (10+2*((L+1:ℕ):ℝ)^2) (2*L+1) (b/2)
      (by positivity) (by positivity),
    off_thin_log_polynomial_under_power 1 1 (b/8) (by norm_num) (by positivity),
    eventually_ge_atTop (12:ℕ)] with N hNum hBill hPoly hLog hN
  intro i hi J h S ε η
  let J' := longInjectiveMiddleLogCut N 11
  let δ := longInjectiveDelta N i
  let ξ := longInjectiveLinkWindowError N i q J'
  let K := (J':ℝ)+3
  let Y := K^2*δ
  let η' := 20000*(J':ℝ)*((N:ℝ)^v)^3*δ
  let α := offThinPositiveTrunkError N i
  let β := offThinPositiveRimError N i q
  let γ := offThinPositiveTipError N i
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN0 : (0:ℝ)<N := zero_lt_one.trans_le hN1
  obtain ⟨h1,hδ,_,_,hS,hLogN,_,hInv,_,_⟩ := hNum i hi
  have hh : 0<h := zero_lt_one.trans_le h1
  have hSqrt : 0<Real.sqrt h := Real.sqrt_pos.2 hh
  have hSqrt1 : 1≤Real.sqrt h := Real.one_le_sqrt.mpr h1
  have hY0 : 0≤Y := by unfold Y; positivity
  have hξ0 : 0≤ξ := by
    have hLog0 := Real.log_nonneg hN1
    unfold ξ longInjectiveLinkWindowError longInjectiveLinkBaseError longInjectiveDegreeRelative longInjectiveDegreeThreshold
    positivity
  have hη'0 : 0≤η' := by unfold η'; positivity
  have hη0 : 0≤η := by unfold η; positivity
  obtain ⟨hYsmall,hηsmall,hBudget⟩ := hBill i hi
  change Y≤1/10 at hYsmall
  change (4*η'+2*ξ+10*Y)*Real.sqrt h≤(N:ℝ)^(3*b/8) at hBudget
  have hRoom : ((J+1:ℕ):ℝ)≤(J':ℝ) := by exact_mod_cast off_long_root_actual_clock_room N hN
  have hK1 : (1:ℝ)≤K := by unfold K; linarith only [Nat.cast_nonneg (α:=ℝ) J']
  have hJK : ((J+3:ℕ):ℝ)≤K := by unfold K; push_cast at hRoom ⊢; linarith
  have hηle : η≤η' := by unfold η η'; gcongr
  have hCorr := wheel_integerCut_corridor hN
    (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
  have hH : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    change sharedBFLD N i=_
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hHlo : (N:ℝ)^(2*sharedCutEta)≤h := hH.symm ▸ hCorr.2.2.1
  have hHhi : h≤N := hH.symm ▸ hCorr.2.2.2
  have hSq : (N:ℝ)^(3*b/8)≤Real.sqrt h := by
    have hLo := Real.sqrt_le_sqrt hHlo
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hN0.le,
      show (2*sharedCutEta)*(1/2:ℝ)=sharedCutEta by ring] at hLo
    exact (Real.rpow_le_rpow_of_exponent_le hN1 hbη.le).trans hLo
  have hBsmall : 4*η'+2*ξ+10*Y≤1 := by
    apply (mul_le_mul_iff_left₀ hSqrt).mp
    rw [one_mul]
    exact hBudget.trans hSq
  have hγ0 : 0≤γ := by unfold γ offThinPositiveTipError; positivity
  have hγle : γ≤(1+K)*δ := by
    unfold γ offThinPositiveTipError
    have H : K/h≤K*δ := by
      rw [show K/h=K*(1/h) by ring]
      exact mul_le_mul_of_nonneg_left hInv (by positivity)
    change δ+((J+3:ℕ):ℝ)/h≤(1+K)*δ
    rw [add_mul,one_mul]
    exact add_le_add le_rfl ((div_le_div_of_nonneg_right hJK hh.le).trans H)
  have hγY : γ≤2*Y := by
    refine hγle.trans ?_
    have H : 1+K≤2*K^2 := by nlinarith only [hK1,mul_nonneg (sub_nonneg.mpr hK1) (show 0≤K+1 by positivity)]
    unfold Y
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right H hδ
  have hArg : ((J+1:ℕ):ℝ)*γ≤2*Y := by
    have H : ((J+1:ℕ):ℝ)≤K := by unfold K; linarith
    calc
      _ ≤ K*((1+K)*δ) := mul_le_mul H hγle hγ0 (by positivity)
      _ ≤ _ := by
        unfold Y
        have H := mul_nonneg (sub_nonneg.mpr hK1) (mul_nonneg (show 0≤K by positivity) hδ)
        nlinarith only [H]
  have hαY : α≤4*Y := by
    let x := ((J+1:ℕ):ℝ)*γ
    have hx : 0≤x := by unfold x; positivity
    have hx1 : |x|≤1 := by
      rw [abs_of_nonneg hx]
      exact (show x≤2*Y from hArg).trans (by linarith only [hYsmall])
    have H := (Real.abs_exp_sub_one_le hx1).trans
      (mul_le_mul_of_nonneg_left (show |x|≤2*Y by rwa [abs_of_nonneg hx]) (by norm_num : (0:ℝ)≤2))
    exact (le_abs_self _).trans (H.trans_eq (by ring))
  have hβY : β≤ξ+8*Y := by
    unfold β offThinPositiveRimError
    apply add_le_add_right
    have H : ((J+3:ℕ):ℝ)^2≤K^2 := pow_le_pow_left₀ (by positivity) hJK 2
    calc
      _ ≤ 8*K^2/h := by gcongr
      _ = (8*K^2)*(1/h) := by ring
      _ ≤ _ := by unfold Y; simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hInv (show 0≤8*K^2 by positivity)
  have hα0 : 0≤α := by
    unfold α offThinPositiveTrunkError
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have hβ0 : 0≤β := by
    unfold β offThinPositiveRimError
    exact add_nonneg hξ0 (by positivity)
  have hα1 : α≤1 := by linarith only [hαY,hYsmall]
  have hβ1 : β≤1 := by linarith only [hβY,hBsmall,hξ0,hη'0,hY0]
  have hγ1 : γ≤1 := by linarith only [hγY,hYsmall]
  have hε0 : 0≤ε := by
    change 0≤(1+α)*(1+β)*(1+γ)-1
    nlinarith only [hα0,hβ0,hγ0,mul_nonneg hα0 hβ0,mul_nonneg hα0 hγ0,
      mul_nonneg hβ0 hγ0,mul_nonneg (mul_nonneg hα0 hβ0) hγ0]
  have hα2 : 1+α≤2 := by linarith only [hα1]
  have hβ2 : 1+β≤2 := by linarith only [hβ1]
  have hγ2 : 1+γ≤2 := by linarith only [hγ1]
  have hε7 : ε≤7 := by
    change (1+α)*(1+β)*(1+γ)-1≤7
    have H : (1+α)*(1+β)*(1+γ)≤(2:ℝ)*2*2 :=
      mul_le_mul (mul_le_mul hα2 hβ2 (by positivity) (by norm_num)) hγ2 (by positivity) (by norm_num)
    linarith
  have hεY : ε≤2*ξ+34*Y := by
    change (1+α)*(1+β)*(1+γ)-1≤_
    have H₁ : α*(1+β)*(1+γ)≤4*α := by
      calc
        _ ≤ α*2*2 := mul_le_mul (mul_le_mul_of_nonneg_left hβ2 hα0) hγ2 (by positivity) (by positivity)
        _ = _ := by ring
    have H₂ : β*(1+γ)≤2*β := by
      calc
        _ ≤ β*2 := mul_le_mul_of_nonneg_left hγ2 hβ0
        _ = _ := by ring
    nlinarith only [H₁,H₂,hαY,hβY,hγY]
  have hErr : ε+η*(1+ε)≤4*(4*η'+2*ξ+10*Y) := by
    have h := mul_le_mul_of_nonneg_left (show 1+ε≤8 by linarith only [hε7]) hη0
    linarith only [h,hηle,hεY,hξ0,hη'0,hY0]
  have hErrRate : (ε+η*(1+ε))*Real.sqrt h≤4*(N:ℝ)^(3*b/8) := by
    refine (mul_le_mul_of_nonneg_right hErr hSqrt.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hBudget (by norm_num)
  have hSlog : S≤Real.log (N:ℝ) := hLogN
  have hSRate : S≤(N:ℝ)^(b/8) := by
    simp only [one_mul,pow_one] at hLog
    linarith only [hSlog,hLog]
  have hSqExp : Real.exp (2*S)=1+2*h := off_long_root_normal_horizon_exp h hh
  have hWidth : (ε+η*(1+ε))*(S*Real.exp (2*S))≤
      12*(N:ℝ)^(b/2)*Real.sqrt h := by
    have hE0 : 0≤ε+η*(1+ε) := by positivity
    have hH := mul_le_mul_of_nonneg_right hErrRate hSqrt.le
    rw [mul_assoc,←pow_two,Real.sq_sqrt hh.le] at hH
    calc
      _ = ((ε+η*(1+ε))*(1+2*h))*S := by rw [hSqExp]; ring
      _ ≤ ((ε+η*(1+ε))*(3*h))*S := by gcongr; linarith
      _ ≤ (12*(N:ℝ)^(3*b/8)*Real.sqrt h)*(N:ℝ)^(b/8) := by
        have H := mul_le_mul_of_nonneg_left hH (show (0:ℝ)≤3 by norm_num)
        apply mul_le_mul _ hSRate hS (by positivity)
        linarith only [H]
      _ = _ := by
        rw [show (12*(N:ℝ)^(3*b/8)*Real.sqrt h)*(N:ℝ)^(b/8)=
          12*((N:ℝ)^(3*b/8)*(N:ℝ)^(b/8))*Real.sqrt h by ring,←Real.rpow_add hN0,
          show 3*b/8+b/8=b/2 by ring]
  have hTail : ((2:ℝ)^J)⁻¹*Real.exp (4*S)≤1 := by
    have H := longInjective_middle_log_tail_numeric N (by omega) h 10 h1 hHhi
    have hExp : Real.exp (4*S)≤Real.exp (36*Real.exp 2*S) := by
      apply Real.exp_le_exp.mpr
      have hOne : (1:ℝ)≤Real.exp 2 := Real.one_le_exp_iff.mpr (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right hOne hS,hS]
    change (1/2:ℝ)^J*Real.exp (36*Real.exp 2*S)≤(N:ℝ)^(-10:ℝ) at H
    rw [←inv_pow,show (2:ℝ)⁻¹=1/2 by norm_num]
    exact (mul_le_mul_of_nonneg_left hExp (by positivity)).trans
      (H.trans (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)))
  have hRest : offThinPositiveRetainedClockBound S J L≤(N:ℝ)^(b/2)*Real.sqrt h := by
    have hFirst : ((2:ℝ)^(J+1))⁻¹*Real.exp (4*S)≤1 := by
      rw [pow_succ,mul_inv_rev]
      calc
        _ = (2:ℝ)⁻¹*(((2:ℝ)^J)⁻¹*Real.exp (4*S)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hTail (by norm_num : (0:ℝ)≤2⁻¹)).trans (by norm_num)
    have hSecond : ((2:ℝ)^(J+1))⁻¹*Real.exp (2*S)≤1 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)).trans hFirst
    have hZ : 0≤1+S := by linarith only [hS]
    have h₁ : S*(1+((2:ℝ)^(J+1))⁻¹*Real.exp (4*S))*
        ((1+((2:ℝ)^(J+1))⁻¹*Real.exp (2*S))^2+((L+1:ℕ):ℝ)^2*(1+S)^(2*L))≤
        S*2*(4+((L+1:ℕ):ℝ)^2*(1+S)^(2*L)) := by
      have hF : 1+((2:ℝ)^(J+1))⁻¹*Real.exp (4*S)≤2 := by linarith only [hFirst]
      have hD : (1+((2:ℝ)^(J+1))⁻¹*Real.exp (2*S))^2≤4 :=
        (pow_le_pow_left₀ (by positivity) (show 1+((2:ℝ)^(J+1))⁻¹*Real.exp (2*S)≤2 by
          linarith only [hSecond]) 2).trans (by norm_num)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hF hS) (add_le_add hD le_rfl)
        (by positivity) (by positivity)
    have h₂ : ((2:ℝ)^J)⁻¹*(2*S*Real.exp (4*S))≤2*S := by
      have H := mul_le_mul_of_nonneg_left hTail (show 0≤2*S by positivity)
      linarith only [H]
    unfold offThinPositiveRetainedClockBound
    refine (add_le_add h₁ h₂).trans ?_
    calc
      _ ≤ (10+2*((L+1:ℕ):ℝ)^2)*(1+Real.log (N:ℝ))^(2*L+1) := by
        let A := ((L+1:ℕ):ℝ)^2
        let Z := 1+Real.log (N:ℝ)
        have hZ1 : 1≤Z := by unfold Z; linarith only [hS,hSlog]
        have hP : 1≤Z^(2*L) := one_le_pow₀ hZ1
        have hComp : (1+S)^(2*L)≤Z^(2*L) :=
          pow_le_pow_left₀ hZ (by unfold Z; linarith only [hSlog]) _
        have hFactor : 10+2*A*(1+S)^(2*L)≤(10+2*A)*Z^(2*L) := by
          rw [add_mul]
          exact add_le_add (le_mul_of_one_le_right (by norm_num) hP)
            (mul_le_mul_of_nonneg_left hComp (by positivity))
        calc
          _ = (10+2*A*(1+S)^(2*L))*S := by unfold A; ring
          _ ≤ (10+2*A)*Z^(2*L)*Z := mul_le_mul hFactor
            (by unfold Z; linarith only [hSlog]) hS (by have hZ0 := zero_le_one.trans hZ1; positivity)
          _ = _ := by change _=(10+2*A)*Z^(2*L+1); rw [pow_succ Z (2*L),mul_assoc]
      _ ≤ _ := hPoly.trans (le_mul_of_one_le_right (by positivity) hSqrt1)
  exact ⟨hα1,hβ1,hγ1,hε0,by linarith only [hRest,hWidth]⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
