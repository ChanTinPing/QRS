module

public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoExtraImageMean
public import TrueFourCycleIndependentOffNativeMultipleRepeatDisjointClockSum
public import BookPrivateCavitySameMStaticTrueDegreeGateHostTemporalNumbers
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

theorem off_native_minimal_two_extra_actual_stopped_one (equal : Bool) (L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∃ D : ℕ,
    ∀ d≥D+offShortReleaseCutoff L N+1,
    ∀ l r k : ℕ,k≤l→k≤r→0<l+(r-k)→l+(r-k)≤offShortReleaseCutoff L N→
    ∀ dial∈Icc (0:ℝ) 1,
    let u := l+(r-k)
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let S := degreeGateNormHorizon h
    let Z := degreeGateRowRounded (N:ℝ) offShortReleaseCutA h
    let q := degreeGateModelQ h 1
    let p := degreeAuxMass N i/degreeAuxMass N 0
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ z∈offNativeMinimalTwoExtraActualRoster equal N d l r k G base,
        |degreeGateNativeMarkedCoefficient N d G 1 dial z|)
      i 0 (physicalCompleteGraph N) ≤
      12*((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^6*(4*(offShortReleaseCutoff L N:ℝ)+2)^2*q*(N:ℝ)*p*
        ((2:ℝ)^(u+1)*((l-k+(r-k)).choose (l-k):ℝ)*
          ((S*((Z:ℝ)/h))^u/(u.factorial:ℝ))) := by
  let a := offShortReleaseCutA
  let c := a/12
  let K : ℝ := 4*L+10
  have ha : 0<a := by norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have hc : 0<c := div_pos ha (by norm_num)
  have hca : 6*c≤a := by unfold c; linarith
  have haε : a≤2*sharedCutEta := by
    norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hcm : 6*c≤1/2 := by norm_num [c,a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [off_native_minimal_two_extra_actual_paid_image_mean equal hc hca (hca.trans haε) hcm K,
    off_native_nested_actual_sharp_all_dial L,off_native_nested_actual_sharp_power L,
    hCast.eventually (degree_gate_actual_temporal_numbers ha),
    (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1,
    eventually_ge_atTop (12:ℕ)] with N hCount hCal hPower hNums hLog hN
  intro i hi
  obtain ⟨D,hD⟩ := hCal i hi
  refine ⟨D,?_⟩
  intro d hd l r k hkl hkr hu hr dial hDial u h S Z q p
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN0 : (0:ℝ)<N := by linarith
  have hh := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
  have hlo : (N:ℝ)^a≤h := (Real.rpow_le_rpow_of_exponent_le hN1 haε).trans hh.2.2.1
  have hp : 0<h := (Real.rpow_pos_of_pos hN0 _).trans_le hlo
  obtain ⟨hZ,hZh,_,_,_,_,_,_,_,_⟩ := hNums h hlo hh.2.2.2
  have hZp : 0<(Z:ℝ) := hp.trans_le hZh
  have hU : k+(l-k)+(r-k)=u := by unfold u; omega
  have hWin : 3+2*(u:ℝ)≤K*(Real.log (N:ℝ))^2 := by
    change 1≤Real.log (N:ℝ) at hLog
    have hCeil := Nat.ceil_lt_add_one (sq_nonneg (Real.log (N:ℝ)))
    have hr' : (u:ℝ)≤(offShortReleaseCutoff L N:ℝ) := by exact_mod_cast hr
    unfold offShortReleaseCutoff at hr'
    push_cast at hr'
    have hLog1 : 1≤(Real.log (N:ℝ))^2 := by nlinarith only [hLog,sq_nonneg (Real.log (N:ℝ)-1)]
    unfold K
    nlinarith only [hr',hCeil,hLog1,mul_nonneg (show 0≤(L:ℝ) by positivity) (sub_nonneg.mpr hLog1)]
  have hpZ : (N:ℝ)*p^2≤Z := (degree_gate_density_physical_prefix N i).symm.le.trans hZh
  have hDmax : l+r ≤ 2*offShortReleaseCutoff L N := by omega
  have huD : u≤2*offShortReleaseCutoff L N := by omega
  have hBound := hCount i hi (2*offShortReleaseCutoff L N) l r k hkl huD hWin Z hZ hpZ
  rw [show 2*((2*offShortReleaseCutoff L N:ℕ):ℝ)+2 =
    4*(offShortReleaseCutoff L N:ℝ)+2 by push_cast; ring] at hBound
  have hThree : 1+2*(N:ℝ)^(-c)≤3 := by
    have ht := Real.rpow_le_rpow_of_exponent_le hN1 (show -c≤0 by linarith)
    rw [Real.rpow_zero] at ht
    linarith
  have hp₀ : 0≤p := by
    have hEnd := (integer_cut_log_and_edges (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hN).1
    change (N:ℝ)^(1/2:ℝ)≤(N.choose 2:ℝ)-3*(lowerCommonSteps N:ℝ) at hEnd
    have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi
    change 0≤degreeAuxMass N i/degreeAuxMass N 0
    simp only [degreeAuxMass,Nat.cast_zero,mul_zero,sub_zero]
    exact div_nonneg (by linarith only [hEnd,hiR,Real.rpow_nonneg (Nat.cast_nonneg N) (1/2:ℝ)])
      (Nat.cast_nonneg _)
  have hDensEq : h=(N:ℝ)*p^2 := degree_gate_density_physical_prefix N i
  have hDensity : (N:ℝ)^2*p^3=(N:ℝ)*h*p := by
    rw [hDensEq]
    ring
  let C : ℝ := ((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^6*(4*(offShortReleaseCutoff L N:ℝ)+2)^2
  let A : ℝ := 4*q*degreeGateForkMass h (l-k) (r-k) k 1
  have hF := degree_gate_fork_mass_pos h hp (l-k) (r-k) k
  have hq : 0≤q := by unfold q degreeGateModelQ; positivity
  have hA : 0≤A := by unfold A; positivity
  let w := ENNReal.ofReal dial
  let : Fact (w≤1) := ⟨by unfold w; simpa using ENNReal.ofReal_le_ofReal hDial.2⟩
  have hw : w.toReal=dial := ENNReal.toReal_ofReal hDial.1
  let F (G : Graph) := ((offNativeMinimalTwoExtraActualRoster equal N d l r k G base).card:ℝ)
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    (offShortReleaseGood N) _ (fun G=>A*F G) 0 i (physicalCompleteGraph N) ?_).trans ?_
  · intro G hg
    have hG : offShortReleaseGood N i G := by simpa using hg
    change _ ≤ A*F G
    unfold F
    rw [mul_comm A,←nsmul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro z hz
    have hNative := degree_gate_native_sector_coefficient_bound N d D l r k G 1 h
      (offNativeNestedCalibration N i) w (by simp) hp (hPower i hi).1
      (by omega) (by omega) (hD G hG w) z (off_native_minimal_two_extra_actual_roster_subset equal N d l r k G base hz)
    rw [hw] at hNative
    refine hNative.trans ?_
    unfold A
    have hP := (hPower i hi).2 u (by omega)
    have hM := mul_le_mul_of_nonneg_right hP (mul_nonneg hq hF)
    nlinarith only [hM]
  · rw [guardedHostMean_mul]
    have hFmean :=
      (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
        (offShortReleaseGood N) F
        (fun G=>((offNativeMinimalTwoExtraPaidImage equal N (2*offShortReleaseCutoff L N) (physicalCompleteOffers N) G l r k).card:ℝ))
        0 i (physicalCompleteGraph N) (fun G _=>by
          change ((offNativeMinimalTwoExtraActualRoster equal N d l r k G base).card:ℝ) ≤
            ((offNativeMinimalTwoExtraPaidImage equal N (2*offShortReleaseCutoff L N) (physicalCompleteOffers N) G l r k).card:ℝ)
          exact_mod_cast Finset.card_le_card (off_native_minimal_two_extra_actual_paid_subset equal N d (2*offShortReleaseCutoff L N) l r k G base hDmax))).trans
        ((off_native_fixed_shape_guard_restrict (physicalCompleteOffers N)
          (offShortReleaseGood N) (t4ActualGood N a) _ (fun _=>by positivity)
          (fun _ _ hg=>hg.2.1) i 0 (physicalCompleteGraph N)).trans hBound)
    refine (mul_le_mul_of_nonneg_left hFmean hA).trans ?_
    have hClk := off_native_fixed_total_clock_exact h hp (l-k) (r-k) k
    rw [hU] at hClk
    let B : ℝ := ((l-k+(r-k)).choose (l-k):ℝ)
    have hS : 0≤S := (degree_gate_normal_horizon_pos h hp).le
    have hFork : degreeGateForkMass h (l-k) (r-k) k 1=h⁻¹^u*(B*S^u/(u.factorial:ℝ)) := by
      unfold B S
      rw [←hClk,←mul_assoc,←mul_pow,inv_mul_cancel₀ hp.ne',one_pow,one_mul]
    change A*(2^(u+1)*C*((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^3*(Z:ℝ)^(u-1)))≤_
    rw [mul_assoc (1+2*(N:ℝ)^(-c)) ((N:ℝ)^2) (p^3),hDensity]
    calc
      _ ≤ A*(2^(u+1)*C*(3*((N:ℝ)*h*p)*(Z:ℝ)^(u-1))) := by
        gcongr
      _ = (12*C*q*(N:ℝ)*p*((2:ℝ)^(u+1)*B*
           ((S*((Z:ℝ)/h))^u/(u.factorial:ℝ))))*(h/(Z:ℝ)) := by
        have hZr : (Z:ℝ)^u=(Z:ℝ)^(u-1)*(Z:ℝ) := by
          rw [←pow_succ]
          congr 1; omega
        unfold A
        rw [hFork,mul_pow,div_pow,hZr,div_eq_mul_inv]
        field_simp [hZp.ne']
        have hPow : h^u*(h⁻¹)^u=1 := by
          rw [←mul_pow,mul_inv_cancel₀ hp.ne',one_pow]
        linear_combination (q*B*S^u*C*p*12)*hPow
      _ ≤ _ := by
        have hRatio : h/(Z:ℝ)≤1 := (div_le_iff₀ hZp).mpr (by simpa only [one_mul] using hZh)
        have hFinal : 0≤12*C*q*(N:ℝ)*p*((2:ℝ)^(u+1)*B*
           ((S*((Z:ℝ)/h))^u/(u.factorial:ℝ))) := by
          unfold C B
          positivity
        simpa only [C,B,mul_assoc] using mul_le_of_le_one_right hFinal hRatio

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
