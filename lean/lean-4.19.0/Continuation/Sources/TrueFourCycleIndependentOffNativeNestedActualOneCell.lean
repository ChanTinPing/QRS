module

public import TrueFourCycleIndependentOffNativeNestedSharpCalibration
public import BookPrivateCavitySameMStaticTrueDegreeGateHostTemporalNumbers
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

/-- In the native left-nested bin the short word is the whole common
positive segment. Distinct right suffix is nonempty. -/
theorem off_native_nested_left_shared_index (W V : DegreeGateWord) :
    (∃ (τ : Offer) (g : Edge) (R : DegreeGateWord),V=W++(τ,g)::R) →
    ∀ j,DegreeGateSharedIndex W V j↔j<W.length := by
  rintro ⟨τ,g,R,rfl⟩ j
  constructor
  · rintro ⟨hj,_,_⟩
    exact hj
  · intro hj
    refine ⟨hj,by simp; omega,?_⟩
    unfold degreeGateAncestorAt
    apply Prod.ext
    · simp [List.take_append,Nat.sub_eq_zero_of_le hj.le]
    · simp [List.getElem_append_left,hj]

set_option maxHeartbeats 650000 in
/-- Actual nested one-cell estimate, uniform up to the same growing
depth. This retains the single-chain factorial and the saved width. -/
theorem off_native_nested_left_actual_stopped_one (L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∃ D : ℕ,
    ∀ d≥D+offShortReleaseCutoff L N+1,
    ∀ l r : ℕ,l<r→ r≤offShortReleaseCutoff L N→
    ∀ dial∈Icc (0:ℝ) 1,
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let S := degreeGateNormHorizon h
    let Z := degreeGateRowRounded (N:ℝ) offShortReleaseCutA h
    let q := degreeGateModelQ h 1
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ z∈offNativeNestedLeftRoster N d l r l G,
        |degreeGateNativeMarkedCoefficient N d G 1 dial z|)
      i 0 (physicalCompleteGraph N) ≤
      24*((l+1)*(r+1)*r:ℕ)*((r:ℝ)+2)^3*q*(N:ℝ)*
        ((2*S*((Z:ℝ)/h))^r/(r.factorial:ℝ)) := by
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
  filter_upwards [off_native_nested_left_actual_paid_image_mean hc hca (hca.trans haε) hcm K base,
    off_native_nested_actual_sharp_all_dial L,off_native_nested_actual_sharp_power L,
    hCast.eventually (degree_gate_actual_temporal_numbers ha),
    (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1,
    eventually_ge_atTop (12:ℕ)] with N hCount hCal hPower hNums hLog hN
  intro i hi
  obtain ⟨D,hD⟩ := hCal i hi
  refine ⟨D,?_⟩
  intro d hd l r hlr hr dial hDial h S Z q
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN0 : (0:ℝ)<N := by linarith
  have hh := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
  have hlo : (N:ℝ)^a≤h := (Real.rpow_le_rpow_of_exponent_le hN1 haε).trans hh.2.2.1
  have hp : 0<h := (Real.rpow_pos_of_pos hN0 _).trans_le hlo
  obtain ⟨hZ,hZh,_,_,_,_,_,_,_,_⟩ := hNums h hlo hh.2.2.2
  have hZp : 0<(Z:ℝ) := hp.trans_le hZh
  have hU : l+(r-l)=r := Nat.add_sub_of_le hlr.le
  have hWin : 2+2*(r:ℝ)≤K*(Real.log (N:ℝ))^2 := by
    have hCeil := Nat.ceil_lt_add_one (sq_nonneg (Real.log (N:ℝ)))
    have hr' : (r:ℝ)≤(offShortReleaseCutoff L N:ℝ) := by exact_mod_cast hr
    unfold offShortReleaseCutoff at hr'
    push_cast at hr'
    change (1:ℝ)≤Real.log (N:ℝ) at hLog
    have hLog1 : 1≤(Real.log (N:ℝ))^2 := by nlinarith only [hLog,sq_nonneg (Real.log (N:ℝ)-1)]
    unfold K
    nlinarith only [hr',hCeil,hLog1,mul_nonneg (show 0≤(L:ℝ) by positivity) (sub_nonneg.mpr hLog1)]
  let p := degreeAuxMass N i/degreeAuxMass N 0
  have hpZ : (N:ℝ)*p^2≤Z := (degree_gate_density_physical_prefix N i).symm ▸ hZh
  have hBound := hCount i hi l r l le_rfl (by simpa only [hU] using hWin) Z hZ hpZ
  simp only [hU] at hBound
  have hThree : 1+2*(N:ℝ)^(-c)≤3 := by
    have ht := Real.rpow_le_rpow_of_exponent_le hN1 (show -c≤0 by linarith)
    rw [Real.rpow_zero] at ht
    linarith only [ht]
  have hDensEq : h=(N:ℝ)*p^2 := degree_gate_density_physical_prefix N i
  have hDensity : (N:ℝ)^2*p^2=(N:ℝ)*h := by
    calc
      _ = (N:ℝ)*((N:ℝ)*p^2) := by ring
      _ = _ := congrArg (fun x : ℝ => (N:ℝ)*x) hDensEq.symm
  let C : ℝ := ((l+1)*(r+1)*r:ℕ)*((r:ℝ)+2)^3
  let A : ℝ := 4*q*degreeGateForkMass h 0 (r-l) l 1
  have hF := degree_gate_fork_mass_pos h hp 0 (r-l) l
  have hq : 0≤q := by unfold q degreeGateModelQ; positivity
  have hA : 0≤A := by unfold A; positivity
  let w := ENNReal.ofReal dial
  let : Fact (w≤1) := ⟨by unfold w; simpa using ENNReal.ofReal_le_ofReal hDial.2⟩
  have hw : w.toReal=dial := ENNReal.toReal_ofReal hDial.1
  let F (G : Graph) := ((offNativeNestedLeftRoster N d l r l G).card:ℝ)
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    (offShortReleaseGood N) _ (fun G=>A*F G) 0 i (physicalCompleteGraph N) ?_).trans ?_
  · intro G hg
    have hG : offShortReleaseGood N i G := by simpa using hg
    change _ ≤ A*F G
    unfold F
    rw [mul_comm A,←nsmul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro z hz
    have hNative := degree_gate_native_sector_coefficient_bound N d D l r l G 1 h
      (offNativeNestedCalibration N i) w (by simp) hp (hPower i hi).1
      (by omega) (by omega) (hD G hG w) z (Finset.mem_filter.mp hz).1
    rw [hw,hU,Nat.sub_self] at hNative
    refine hNative.trans ?_
    unfold A
    have hP := (hPower i hi).2 r (by omega)
    have hM := mul_le_mul_of_nonneg_right hP (mul_nonneg hq hF)
    nlinarith only [hM]
  · rw [guardedHostMean_mul]
    have hFmean :=
      (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
        (offShortReleaseGood N) F
        (fun G=>((offNativeNestedLeftPaidImage N (physicalCompleteOffers N) G l r l base).card:ℝ))
        0 i (physicalCompleteGraph N) (fun G _=>by
          change ((offNativeNestedLeftRoster N d l r l G).card:ℝ) ≤
            ((offNativeNestedLeftPaidImage N (physicalCompleteOffers N) G l r l base).card:ℝ)
          exact_mod_cast Finset.card_le_card (off_native_nested_left_actual_paid_subset N d l r l G base))).trans
        ((off_native_fixed_shape_guard_restrict (physicalCompleteOffers N)
          (offShortReleaseGood N) (t4ActualGood N a) _ (fun _=>by positivity)
          (fun _ _ hg=>hg.2.1) i 0 (physicalCompleteGraph N)).trans hBound)
    refine (mul_le_mul_of_nonneg_left hFmean hA).trans ?_
    have hClk := off_native_fixed_total_clock_exact h hp 0 (r-l) l
    simp only [Nat.zero_add,Nat.add_zero,Nat.choose_zero_right,hU,Nat.cast_one,one_mul] at hClk
    have hFork : degreeGateForkMass h 0 (r-l) l 1=h⁻¹^r*(S^r/(r.factorial:ℝ)) := by
      rw [←hClk,←mul_assoc,←mul_pow,inv_mul_cancel₀ hp.ne',one_pow,one_mul]
    change A*(2^(r+1)*C*((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(Z:ℝ)^(r-1)))≤_
    rw [mul_assoc (1+2*(N:ℝ)^(-c)) ((N:ℝ)^2) (p^2),hDensity]
    calc
      _ ≤ A*(2^(r+1)*C*(3*((N:ℝ)*h)*(Z:ℝ)^(r-1))) := by
        gcongr
      _ = (24*C*q*(N:ℝ)*((2*S*((Z:ℝ)/h))^r/(r.factorial:ℝ)))*(h/(Z:ℝ)) := by
        have hZr : (Z:ℝ)^r=(Z:ℝ)^(r-1)*(Z:ℝ) := by
          rw [←pow_succ]
          congr 1; omega
        unfold A
        rw [hFork,pow_succ,mul_pow,mul_pow,div_pow,hZr,div_eq_mul_inv]
        field_simp [hZp.ne']
        have hPow : h^r*(h⁻¹)^r=1 := by
          rw [←mul_pow,mul_inv_cancel₀ hp.ne',one_pow]
        linear_combination (q*S^r*C*24)*hPow
      _ ≤ _ := by
        have hRatio : h/(Z:ℝ)≤1 := (div_le_iff₀ hZp).mpr (by simpa only [one_mul] using hZh)
        have hS : 0≤S := (degree_gate_normal_horizon_pos h hp).le
        have hNonneg : 0≤24*C*q*(N:ℝ)*((2*S*((Z:ℝ)/h))^r/(r.factorial:ℝ)) := by
          unfold C
          positivity
        simpa only [C,mul_assoc] using mul_le_of_le_one_right hNonneg hRatio

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
