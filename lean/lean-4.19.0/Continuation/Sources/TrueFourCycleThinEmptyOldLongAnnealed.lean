module

public import TrueFourCycleThinEmptyOldLongPrice
public import TrueFourCycleThinPositiveNormalize
public import TrueFourCycleIndependentOffNativeTrueLongRootForkSharpGradient
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

private theorem off_thin_empty_old_clock_scale :
    ∀ᶠ N : ℕ in atTop,∀ i≤sharedBFLH N,
      let h := sharedBFLD N i
      offThinEmptyOldClockCharge (longInjectiveMiddleLogCut N 10) h≤
        8*(N:ℝ)^(longInjectiveGradGain/2)*Real.sqrt h := by
  let c := (36*Real.exp 2+10)/Real.log 2
  let b := longInjectiveGradGain
  have hc : 0<c := by unfold c; exact div_pos (by positivity) (Real.log_pos (by norm_num))
  have hb : 0<b := div_pos terminalUniformDegreeExponent_pos (by norm_num)
  filter_upwards [off_long_root_actual_clock_numbers,
    off_thin_log_polynomial_under_power (c+2) 1 (b/2) (by positivity) (by positivity),
    eventually_ge_atTop (12:ℕ)] with N hNum hPoly hN
  intro i hi h
  let J := longInjectiveMiddleLogCut N 10
  let S := degreeGateNormHorizon h
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hLog0 := Real.log_nonneg hN1
  have h1 := (hNum i hi).1
  have hh : 0<h := zero_lt_one.trans_le h1
  have hSqrt := Real.one_le_sqrt.mpr h1
  have hCeil : (J:ℝ)<c*Real.log (N:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hCut : ((J+1:ℕ):ℝ)≤(c+2)*(1+Real.log (N:ℝ)) := by
    push_cast
    nlinarith only [hCeil,hLog0,hc]
  have hCut' : ((J+1:ℕ):ℝ)≤(N:ℝ)^(b/2) := hCut.trans (by simpa only [pow_one] using hPoly)
  have hExp : Real.exp (2*S)≤3*h := by
    unfold S degreeGateNormHorizon
    rw [off_long_root_normal_horizon_exp h hh]
    change 1≤h at h1
    linarith
  unfold offThinEmptyOldClockCharge
  change ((8:ℝ)/3*((J+1:ℕ):ℝ)/h)*Real.exp (2*S)≤_
  calc
    _ ≤ ((8:ℝ)/3*((J+1:ℕ):ℝ)/h)*(3*h) := by gcongr
    _ = 8*((J+1:ℕ):ℝ) := by field_simp [hh.ne']
    _ ≤ 8*(N:ℝ)^(b/2) := mul_le_mul_of_nonneg_left hCut' (by norm_num)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hSqrt

private theorem off_thin_empty_coeff_common_depth (L : ℕ) :
    ∃ D : ℕ→ℕ→ℕ,∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ d≥D N i,∀ G,
      offShortReleaseGood N i G → ∀ dial∈Icc (0:ℝ) 1,∀ a b : ℕ,
      a+b≤longInjectiveMiddleLogCut N 10 →
      ∀ z∈degreeGateNativeMarkedSector N d a b 0 G,
        |degreeGateNativeMarkedCoefficient N d G 1 dial z|≤
          (4*degreeGateModelQ (sharedBFLD N i) 1)*degreeGateForkMass (sharedBFLD N i) a b 0 1 := by
  let ready (N i D : ℕ) :=
    ∀ d≥D,∀ G,offShortReleaseGood N i G→∀ dial∈Icc (0:ℝ) 1,∀ a b : ℕ,
      a+b≤longInjectiveMiddleLogCut N 10 →
      ∀ z∈degreeGateNativeMarkedSector N d a b 0 G,
        |degreeGateNativeMarkedCoefficient N d G 1 dial z|≤
          (4*degreeGateModelQ (sharedBFLD N i) 1)*degreeGateForkMass (sharedBFLD N i) a b 0 1
  have hAll : ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∃ D : ℕ,ready N i D := by
    filter_upwards [off_thin_empty_all_dial_sector_envelope L,
      off_thin_native_log_cut_le_old L] with N hN hJ
    intro i hi
    obtain ⟨D,hD⟩ := hN i hi
    refine ⟨D+offShortReleaseCutoff L N+1,?_⟩
    intro d hd G hg b hb a a' hk z hz
    have hh : sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i := by
      rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
      rfl
    rw [hh]
    exact hD d hd G hg b hb a a' (hk.trans hJ) z hz
  let D (N i : ℕ) := if h : ∃ D,ready N i D then h.choose else 0
  refine ⟨D,?_⟩
  filter_upwards [hAll] with N hN
  intro i hi
  have h := hN i hi
  simpa only [D,dite_eq_left h] using h.choose_spec

/-- All-depth annealed absolute bill on the true thin accepted
trajectory for the zero-common, long old sole-alias sector. -/
theorem off_thin_empty_old_long_actual_abs_annealed (r : ℕ) (base : Offer) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ (D : ℕ→ℕ→ℕ) (B : ℕ→ℕ→ℝ),
      (∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∀ d≥D N i,
        ordinaryJointThinChargeMean r N i
          (fun G=>|offThinEmptyOldLongScore N d (longInjectiveMiddleLogCut N 10) L G base|)≤B N i) ∧
      Tendsto (fun N : ℕ=>(∑ i∈ordinaryThinBand N,B N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  obtain ⟨q,hCount⟩ := off_thin_empty_old_long_actual_card_schedule r
  obtain ⟨C,hC,hGrad⟩ := off_long_root_sharp_actual_gradient
  let b := longInjectiveGradGain
  let g := b/2
  have hb : 0<b := div_pos terminalUniformDegreeExponent_pos (by norm_num)
  have hGain : 0<b-g := by unfold g; linarith
  refine ⟨2*(q+1),?_⟩
  intro L hL
  obtain ⟨D,hD⟩ := off_thin_empty_coeff_common_depth L
  let D' (N i : ℕ) := max (D N i) (longInjectiveMiddleLogCut N 10+1)
  let B : ℕ→ℕ→ℝ := offLongRootNativeHarmonic (18*C*8) (b-g)
  have hB0 : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,0≤B N i := by
    filter_upwards [off_short_release_actual_harmonic_grid] with N hGrid
    intro i hi
    have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi.le
    have hm : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hiR,hGrid.1]
    unfold B offLongRootNativeHarmonic
    positivity
  refine ⟨D',B,?_,?_⟩
  · filter_upwards [hCount,hGrad,hD,off_long_root_actual_clock_numbers,
      off_thin_positive_fresh_clock_bill q L,off_thin_empty_old_clock_scale,
      off_short_release_deep_guard_live_lower,hB0,eventually_ge_atTop (12:ℕ)] with
      N hCount hGrad hD hNum hClock hOldClock hLive hB hN
    intro i hi d hd
    let J := longInjectiveMiddleLogCut N 10
    let A (G : Graph) := |offThinEmptyOldLongScore N d J L G base|
    have hi' : i<lowerCommonSteps N := (mem_Ico.mp hi).2
    have hDepth : J<d := lt_of_lt_of_le (Nat.lt_succ_self J) ((le_max_right _ _).trans hd)
    have hD' : D N i≤d := (le_max_left _ _).trans hd
    change guardedHostMean (physicalCompleteOffers N) (offLongRootJointGuard r N)
      A i 0 (physicalCompleteGraph N)≤B N i
    refine (degree_gate_guarded_mean_mono_terminal (physicalCompleteOffers N) (offLongRootJointGuard r N)
      A (fun _=>B N i) i 0 (physicalCompleteGraph N) ?_).trans
      (degree_gate_guarded_mean_const_le _ _ _ (hB i hi') _ _ _)
    intro G hg
    rw [Nat.zero_add] at hg
    let h := sharedBFLD N i
    let p := sharedBFLp N i
    let d₀ := (N:ℝ)*p
    let K := C*Real.sqrt (N:ℝ)*(N:ℝ)^(-b)
    let W := offThinEmptyOldClockCharge J h
    have hSharp := hg.2.1.1
    have hI : i≤sharedBFLH N := hSharp.1
    obtain ⟨h₁,_,_,_,hS,_,_,_,_,_⟩ := hNum i hI
    have hh : 0<h := zero_lt_one.trans_le h₁
    have hp : 0<p := longInjective_density_pos hN hI
    have hRows := sharedBFL_state_live hN (by norm_num [canonicalBFLM]) (by norm_num [canonicalBFLM]) hSharp
    have hm : 0<(G.toFinset.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hRows.2.2.1
    have hMass : (G.toFinset.card:ℝ)=lowerCommonM₀ N-3*(i:ℝ) := by
      rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
      exact hRows.2.1
    have hOffer : (G.toFinset.card:ℝ)*h/6≤((liveProposals (physicalCompleteOffers N) G).card:ℝ) := by
      rw [hMass]
      exact hLive i G hg.1.1
    obtain ⟨hα,hβ,hγ,_,_⟩ := hClock i hI
    have hW : 0≤W := by unfold W offThinEmptyOldClockCharge; positivity
    have hCount' (e : Edge) (he : e∈G.toFinset) (w : ℕ×ℕ)
        (hw : w∈offNativeRootForkLongLengths J L) :
        (((offThinEmptyCell N d w.1 w.2 G base true).filter (fun z=>z.1=e)).card:ℝ)≤
          (4*((J+1:ℕ):ℝ)/d₀)*h^(w.1+w.2) := by
      rcases w with ⟨a,b'⟩
      have hKeep := (off_thin_empty_old_long_lengths_mem J L (a,b')).mp hw
      change a+b'≤J ∧ (L<a ∨ L<b') at hKeep
      exact hCount i G hg base hβ e he a b' (by omega) hKeep.1 d hDepth
    have hCoef (dial : ℝ) (hb : dial∈Icc (0:ℝ) 1) (w : ℕ×ℕ)
        (hw : w∈offNativeRootForkLongLengths J L)
        (z : DegreeGateHostMarkedObject) (hz : z∈offThinEmptyCell N d w.1 w.2 G base true) :
        |degreeGateNativeMarkedCoefficient N d G 1 dial z|≤
          (4*degreeGateModelQ h 1)*degreeGateForkMass h w.1 w.2 0 1 := by
      obtain ⟨hZ,_⟩ := (off_thin_empty_cell_mem N d w.1 w.2 G base true z).mp hz
      exact hD i hi'.le d hD' G hg.1 dial hb w.1 w.2
        ((off_thin_empty_old_long_lengths_mem J L w).mp hw).1 z hZ
    have hPrice := off_thin_empty_old_long_host_abs_price N i d J L G base K (by unfold K; positivity)
      hh hp (by omega) (fun e _=>hGrad r i G hg.2.2 base e) hCount' hCoef
    exact off_thin_actual_ordinary_host_harmonic_normalize N i hN hi'.le G
      (offThinEmptyOldLongScore N d J L G base) C 8 b g W hC.le (by norm_num) hW
      hm hOffer hPrice (hOldClock i hI)
  · apply squeeze_zero' _ _ (off_long_root_native_harmonic_small (18*C*8) (b-g) (by positivity) hGain)
    · filter_upwards [hB0] with N hB
      exact div_nonneg (Finset.sum_nonneg (fun i hi=>hB i (mem_Ico.mp hi).2))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · filter_upwards [hB0] with N hB
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact mem_range.mpr (mem_Ico.mp hi).2
      · intro i hi _
        exact hB i (mem_range.mp hi)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
