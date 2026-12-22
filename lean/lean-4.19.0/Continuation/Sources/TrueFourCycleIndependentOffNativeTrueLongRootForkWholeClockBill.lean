module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkActualCountSchedule
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set Real JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators Topology
noncomputable section

private theorem off_long_root_signed_poly_small (L : ℕ) (g : ℝ) (hg : 0<g) :
    ∀ᶠ N : ℕ in atTop,2+((L+1:ℕ):ℝ)^2*(1+Real.log (N:ℝ))^(2*L)≤(N:ℝ)^g := by
  let e := g/(4*(L:ℝ)+4)
  have he : 0<e := by unfold e; positivity
  have hn : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := hn.eventually ((isLittleO_log_rpow_atTop he).bound (show 0<(1/2:ℝ) by norm_num))
  have hE := ((tendsto_rpow_atTop he).comp hn).eventually_ge_atTop (2:ℝ)
  have hC := ((tendsto_rpow_atTop (show 0<g/2 by positivity)).comp hn).eventually_ge_atTop
    (2+((L+1:ℕ):ℝ)^2)
  filter_upwards [hlog,hE,hC,eventually_ge_atTop (12:ℕ)] with N hLog hE hC hN
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN0 := zero_lt_one.trans_le hN1
  have hL : Real.log (N:ℝ)≤(1/2:ℝ)*(N:ℝ)^e := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hN1),
      abs_of_nonneg (Real.rpow_nonneg hN0.le _)] using hLog
  change (2:ℝ)≤(N:ℝ)^e at hE
  have hP : (1+Real.log (N:ℝ))^(2*L)≤(N:ℝ)^(g/2) := by
    refine (pow_le_pow_left₀ (by linarith [Real.log_nonneg hN1])
      (show 1+Real.log (N:ℝ)≤(N:ℝ)^e by linarith only [hL,hE]) _).trans ?_
    rw [←Real.rpow_mul_natCast hN0.le]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    unfold e
    push_cast
    have hD : 0<4*(L:ℝ)+4 := by positivity
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hD).2
    nlinarith only [hg]
  have hG : 1≤(N:ℝ)^(g/2) := Real.one_le_rpow hN1 (by positivity)
  calc
    _ ≤ (2+((L+1:ℕ):ℝ)^2)*(N:ℝ)^(g/2) := by
      nlinarith only [mul_le_mul_of_nonneg_left hP (sq_nonneg ((L+1:ℕ):ℝ)),hG]
    _ ≤ (N:ℝ)^(g/2)*(N:ℝ)^(g/2) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by rw [←Real.rpow_add hN0]; congr 1; ring

theorem off_long_root_actual_whole_clock_bill (q L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤sharedBFLH N,
      let h := sharedBFLD N i
      let J := longInjectiveMiddleLogCut N 10
      let X := (N:ℝ)^offLongRootV
      let δ := longInjectiveDelta N i
      let E := offLongRootGeomError N i q
      let η := 20000*((J+1:ℕ):ℝ)*X^3*δ
      let S := Real.log (1+2*h)/2
      |(∑ j∈range (J+1),(-2*S)^j/(j.factorial:ℝ))-(offNativeSignedShortArmPoly L S)^2|+
          (E+η*(1+E))*(∑ p∈offNativeRootForkLongLengths J L,
            |offNativeSignedArm S p.1*offNativeSignedArm S p.2|) ≤
        4*(N:ℝ)^(3*longInjectiveGradGain/8)*Real.sqrt h := by
  let a := 3*longInjectiveGradGain/8
  let v := offLongRootV
  have ha : 0<a := by norm_num [a,longInjectiveGradGain,
    terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hv : 0<v := by norm_num [v,offLongRootV,longInjectiveGradGain,
    terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hγ : 4*v<longInjectiveGamma := by
    norm_num [v,offLongRootV,longInjectiveGradGain,longInjectiveGamma,longInjectiveEta,
      longInjectiveSlack,terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hGain : longInjectiveSlack+4*v<a := by
    unfold a v offLongRootV longInjectiveSlack
    have := longInjective_exponents.1
    unfold longInjectiveSlack at this
    linarith
  filter_upwards [off_long_root_signed_poly_small L a ha,off_long_root_actual_clock_numbers,
    eventually_longInjective_common_window_bill q 11 v (by norm_num) hv hγ hGain,
    eventually_longInjective_actual_window_rate q 11 (by norm_num) v hv (by linarith),
    eventually_ge_atTop (12:ℕ)] with N hPoly hNum hBill hWin hN
  intro i hi h J X δ E η S
  let J' := longInjectiveMiddleLogCut N 11
  let ξ := longInjectiveLinkWindowError N i q J'
  let Y := ((J':ℝ)+3)^2*δ
  let η' := 20000*(J':ℝ)*X^3*δ
  obtain ⟨h1,hδ,_,hX,hS,hLog,_,_,_,_⟩ := hNum i hi
  obtain ⟨hY,hη',hBudget⟩ := hBill i hi
  have hξ₁ := (hWin i hi).2.2.2.2.2.1
  have hη : η≤η' := by
    unfold η η'
    have hJ : ((J+1:ℕ):ℝ)≤J' := by exact_mod_cast off_long_root_actual_clock_room N hN
    gcongr
  have hEeq : E=ξ+4*Y := by
    change ξ+4*((J':ℝ)+3)^2*δ=ξ+4*(((J':ℝ)+3)^2*δ)
    ring
  have hE : E≤(7/5:ℝ) := by
    rw [hEeq]
    change Y≤1/10 at hY
    change ξ≤1 at hξ₁
    linarith only [hY,hξ₁]
  have hη₀ : 0≤η := by unfold η; positivity
  have h0 : 0≤Y := by unfold Y; positivity
  have hDegree : 0≤longInjectiveDegreeRelative N i := (hWin i hi).2.1
  have hξ₀ : 0≤ξ := by
    unfold ξ longInjectiveLinkWindowError longInjectiveLinkBaseError
    positivity
  have hE₀ : 0≤E := by rw [hEeq]; positivity
  have hErr : E+η*(1+E)≤4*η'+2*ξ+10*Y := by
    have hM := mul_le_mul_of_nonneg_left (show 1+E≤4 by linarith) hη₀
    linarith only [hM,hEeq,hη,h0,hξ₀]
  have hh := zero_lt_one.trans_le h1
  have hSqrt : 0<Real.sqrt h := Real.sqrt_pos.2 hh
  have hSqrt1 := Real.one_le_sqrt.mpr h1
  have hS' : S=degreeGateNormHorizon h := rfl
  have hP := off_long_root_signed_clock_poly_bill N L S (by rwa [hS']) (by rwa [hS'])
  have hPS : |(∑ j∈range (J+1),(-2*S)^j/(j.factorial:ℝ))-(offNativeSignedShortArmPoly L S)^2|≤(N:ℝ)^a := by
    refine hP.trans ?_
    apply le_trans _ hPoly
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by have := hS; rw [←hS'] at this; linarith)
      (by have := hLog; rw [←hS'] at this; linarith) _
  have hW := off_long_root_unsigned_clock_envelope J L S (by rwa [hS'])
  rw [show Real.exp (2*S)=1+2*h from off_long_root_normal_horizon_exp h hh] at hW
  have hEB : (E+η*(1+E))*Real.sqrt h≤(N:ℝ)^a :=
    (mul_le_mul_of_nonneg_right hErr hSqrt.le).trans hBudget
  have hEW : (E+η*(1+E))*(1+2*h) ≤ 3*((N:ℝ)^a*Real.sqrt h) := by
    have H := mul_le_mul_of_nonneg_right hEB hSqrt.le
    have H' : (E+η*(1+E))*h ≤ (N:ℝ)^a*Real.sqrt h := by
      rwa [mul_assoc,←pow_two,Real.sq_sqrt hh.le] at H
    exact (mul_le_mul_of_nonneg_left (show 1+2*h≤3*h by linarith)
      (show 0≤E+η*(1+E) by positivity)).trans (by nlinarith only [H'])
  have hPS' := hPS.trans (le_mul_of_one_le_right (Real.rpow_nonneg (by positivity) _) hSqrt1)
  have hErr' := (mul_le_mul_of_nonneg_left hW (show 0≤E+η*(1+E) by positivity)).trans hEW
  exact (add_le_add hPS' hErr').trans_eq (by unfold a; ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
