module

public import TrueFourCycleIndependentOffNativeMultipleRepeatDisjointImageMean
public import BookPrivateCavitySameMStaticTrueDegreeGateHostTemporalNumbers
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

theorem off_native_multi_disjoint_actual_stopped_one (equal : Bool) (L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∃ D : ℕ,
    ∀ d≥D+offShortReleaseCutoff L N+1,
    ∀ l r k : ℕ,k≤l→k≤r→2≤l+(r-k)→l+(r-k)≤offShortReleaseCutoff L N→
    ∀ dial∈Icc (0:ℝ) 1,
    let u := l+(r-k)
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let S := degreeGateNormHorizon h
    let Z := degreeGateRowRounded (N:ℝ) offShortReleaseCutA h
    let q := degreeGateModelQ h 1
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ z∈offNativeMultiDisjointActualRoster equal N d l r k G base,
        |degreeGateNativeMarkedCoefficient N d G 1 dial z|)
      i 0 (physicalCompleteGraph N) ≤
      12*((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^5*(4*(offShortReleaseCutoff L N:ℝ)+2)^3*q*(N:ℝ)*
        ((2:ℝ)^(u+1)*((l-k+(r-k)).choose (l-k):ℝ)*
          ((S*((Z:ℝ)/h))^u/(u.factorial:ℝ)))*h⁻¹ := by
  let a := offShortReleaseCutA
  let c := a/12
  let K : ℝ := 4*L+8
  have ha : 0<a := by norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have hc : 0<c := div_pos ha (by norm_num)
  have hca : 6*c≤a := by unfold c; linarith
  have haε : a≤2*sharedCutEta := by
    norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hcm : 6*c≤1/2 := by norm_num [c,a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [off_native_multi_disjoint_actual_paid_image_mean equal hc hca (hca.trans haε) hcm K,
    off_native_nested_actual_sharp_all_dial L,off_native_nested_actual_sharp_power L,
    hCast.eventually (degree_gate_actual_temporal_numbers ha),
    (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1,
    eventually_ge_atTop (12:ℕ)] with N hCount hCal hPower hNums hLog hN
  intro i hi
  obtain ⟨D,hD⟩ := hCal i hi
  refine ⟨D,?_⟩
  intro d hd l r k hkl hkr hu hr dial hDial u h S Z q
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN0 : (0:ℝ)<N := by linarith
  have hh := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
  have hlo : (N:ℝ)^a≤h := (Real.rpow_le_rpow_of_exponent_le hN1 haε).trans hh.2.2.1
  have hp : 0<h := (Real.rpow_pos_of_pos hN0 _).trans_le hlo
  obtain ⟨hZ,hZh,_,_,_,_,_,_,_,_⟩ := hNums h hlo hh.2.2.2
  have hZp : 0<(Z:ℝ) := hp.trans_le hZh
  have hU : k+(l-k)+(r-k)=u := by unfold u; omega
  have hWin : 2+2*(u:ℝ)≤K*(Real.log (N:ℝ))^2 := by
    have hCeil := Nat.ceil_lt_add_one (sq_nonneg (Real.log (N:ℝ)))
    have hr' : (u:ℝ)≤(offShortReleaseCutoff L N:ℝ) := by exact_mod_cast hr
    unfold offShortReleaseCutoff at hr'
    push_cast at hr'
    change (1:ℝ)≤Real.log (N:ℝ) at hLog
    have hLog1 : 1≤(Real.log (N:ℝ))^2 := by nlinarith only [hLog,sq_nonneg (Real.log (N:ℝ)-1)]
    unfold K
    nlinarith only [hr',hCeil,hLog1,mul_nonneg (show 0≤(L:ℝ) by positivity) (sub_nonneg.mpr hLog1)]
  let p := degreeAuxMass N i/degreeAuxMass N 0
  have hpZ : (N:ℝ)*p^2≤Z := (degree_gate_density_physical_prefix N i).symm.le.trans hZh
  have hDmax : l+r ≤ 2*offShortReleaseCutoff L N := by omega
  have huD : u≤2*offShortReleaseCutoff L N := by omega
  have hBound := hCount i hi (2*offShortReleaseCutoff L N) l r k hkl huD hWin Z hZ hpZ
  rw [show 2*((2*offShortReleaseCutoff L N:ℕ):ℝ)+2 = 4*(offShortReleaseCutoff L N:ℝ)+2 by push_cast; ring] at hBound
  have hThree : 1+2*(N:ℝ)^(-c)≤3 := by
    have ht := Real.rpow_le_rpow_of_exponent_le hN1 (show -c≤0 by linarith)
    rw [Real.rpow_zero] at ht
    linarith
  have hDensEq : h=(N:ℝ)*p^2 := degree_gate_density_physical_prefix N i
  have hDensity : (N:ℝ)^2*p^2=(N:ℝ)*h := by
    calc
      _ = (N:ℝ)*((N:ℝ)*p^2) := by ring
      _ = _ := congrArg (fun x : ℝ => (N:ℝ)*x) hDensEq.symm
  let C : ℝ := ((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^5*(4*(offShortReleaseCutoff L N:ℝ)+2)^3
  let A : ℝ := 4*q*degreeGateForkMass h (l-k) (r-k) k 1
  have hF := degree_gate_fork_mass_pos h hp (l-k) (r-k) k
  have hq : 0≤q := by unfold q degreeGateModelQ; positivity
  have hA : 0≤A := by unfold A; positivity
  let w := ENNReal.ofReal dial
  let : Fact (w≤1) := ⟨by unfold w; simpa using ENNReal.ofReal_le_ofReal hDial.2⟩
  have hw : w.toReal=dial := ENNReal.toReal_ofReal hDial.1
  let F (G : Graph) := ((offNativeMultiDisjointActualRoster equal N d l r k G base).card:ℝ)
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
      (by omega) (by omega) (hD G hG w) z (off_native_multi_disjoint_actual_roster_subset equal N d l r k G base hz)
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
        (fun G=>((offNativeMultiDisjointPaidImage equal N (2*offShortReleaseCutoff L N) (physicalCompleteOffers N) G l r k).card:ℝ))
        0 i (physicalCompleteGraph N) (fun G _=>by
          change ((offNativeMultiDisjointActualRoster equal N d l r k G base).card:ℝ) ≤ ((offNativeMultiDisjointPaidImage equal N (2*offShortReleaseCutoff L N) (physicalCompleteOffers N) G l r k).card:ℝ)
          exact_mod_cast Finset.card_le_card (off_native_multi_disjoint_actual_paid_subset equal N d (2*offShortReleaseCutoff L N) l r k G base hDmax))).trans
        ((off_native_fixed_shape_guard_restrict (physicalCompleteOffers N)
          (offShortReleaseGood N) (t4ActualGood N a) _ (fun _=>by positivity)
          (fun _ _ hg=>hg.2.1) i 0 (physicalCompleteGraph N)).trans hBound)
    refine (mul_le_mul_of_nonneg_left hFmean hA).trans ?_
    have hClk := off_native_fixed_total_clock_exact h hp (l-k) (r-k) k
    rw [hU] at hClk
    let B : ℝ := ((l-k+(r-k)).choose (l-k):ℝ)
    have hFork : degreeGateForkMass h (l-k) (r-k) k 1=h⁻¹^u*(B*S^u/(u.factorial:ℝ)) := by
      unfold B S
      rw [←hClk,←mul_assoc,←mul_pow,inv_mul_cancel₀ hp.ne',one_pow,one_mul]
    change A*(2^(u+1)*C*((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(Z:ℝ)^(u-2)))≤_
    rw [mul_assoc (1+2*(N:ℝ)^(-c)) ((N:ℝ)^2) (p^2),hDensity]
    calc
      _ ≤ A*(2^(u+1)*C*(3*((N:ℝ)*h)*(Z:ℝ)^(u-2))) := by
        gcongr
      _ = (12*C*q*(N:ℝ)*((2:ℝ)^(u+1)*B*
           ((S*((Z:ℝ)/h))^u/(u.factorial:ℝ))))*(h/(Z:ℝ)^2) := by
        have hZr : (Z:ℝ)^u=(Z:ℝ)^(u-2)*(Z:ℝ)^2 := by
          rw [←pow_add]
          congr 1; omega
        unfold A
        rw [hFork,mul_pow,div_pow,hZr,div_eq_mul_inv]
        field_simp [hZp.ne']
        have hPow : h^u*(h⁻¹)^u=1 := by
          rw [←mul_pow,mul_inv_cancel₀ hp.ne',one_pow]
        linear_combination (q*B*S^u*C*12)*hPow
      _ ≤ _ := by
        have hS : 0≤S := (degree_gate_normal_horizon_pos h hp).le
        have hc : 0≤12*C*q*(N:ℝ)*((2:ℝ)^(u+1)*B*((S*((Z:ℝ)/h))^u/(u.factorial:ℝ))) := by
          unfold C B
          positivity
        have hRatio : h/(Z:ℝ)^2 ≤ h⁻¹ := by
          have hsq : h^2 ≤ (Z:ℝ)^2 := pow_le_pow_left₀ hp.le hZh 2
          calc
            h/(Z:ℝ)^2 ≤ h/h^2 := div_le_div_of_nonneg_left hp.le (sq_pos_of_pos hp) hsq
            _ = h⁻¹ := by field_simp [hp.ne']
        simpa only [C,B,mul_assoc] using mul_le_mul_of_nonneg_left hRatio hc

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
