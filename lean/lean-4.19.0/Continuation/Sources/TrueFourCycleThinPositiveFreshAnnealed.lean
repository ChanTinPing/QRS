module

public import TrueFourCycleThinPositiveWholeClockBill
public import TrueFourCycleIndependentOffNativeTrueLongRootForkSharpGradient
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

private theorem off_thin_positive_eventual_room (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,L≤longInjectiveMiddleLogCut N 10 := by
  let C := (36*Real.exp 2+10)/Real.log 2
  have hC : 0<C := by unfold C; exact div_pos (by positivity) (Real.log_pos (by norm_num))
  have H : Tendsto (fun N : ℕ=>Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [H.eventually_ge_atTop ((L:ℝ)/C)] with N hn
  have h : (L:ℝ)≤C*Real.log (N:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hC).mp hn
  exact_mod_cast h.trans (Nat.le_ceil (C*Real.log (N:ℝ)))

/-- All-depth annealed absolute bill on the true guarded thin
trajectory for the positive-common, long fresh sole-alias sector.
The absolute value is outside the same-host signed dial integral. -/
theorem off_thin_positive_fresh_actual_abs_annealed
    (r : ℕ) (base : Offer) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ (D : ℕ→ℕ→ℕ) (B : ℕ→ℕ→ℝ),
      (∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∀ d≥D N i,
        ordinaryJointThinChargeMean r N i
          (fun G=>|offThinPositiveFreshNativeScore N d (longInjectiveMiddleLogCut N 10) L G base|)≤B N i) ∧
      Tendsto (fun N : ℕ=>(∑ i∈ordinaryThinBand N,B N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  obtain ⟨q,hCount⟩ := off_thin_positive_fresh_native_card_schedule r
  obtain ⟨C,hC,hGrad⟩ := off_long_root_sharp_actual_gradient
  obtain ⟨D,hD⟩ := off_thin_atom_clean_actual_coefficient_schedule r
  let b := longInjectiveGradGain
  let g := b/2
  have hb : 0<b := div_pos terminalUniformDegreeExponent_pos (by norm_num)
  have hGain : 0<b-g := by unfold g; linarith
  refine ⟨max 3 (2*(q+1)),?_⟩
  intro L hL
  let D' (N i : ℕ) := max (D N i) (longInjectiveMiddleLogCut N 10+1)
  let B : ℕ→ℕ→ℝ := offLongRootNativeHarmonic (18*C*13) (b-g)
  have hB0 : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,0≤B N i := by
    filter_upwards [off_short_release_actual_harmonic_grid] with N hGrid
    intro i hi
    have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi.le
    have hm : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hiR,hGrid.1]
    unfold B offLongRootNativeHarmonic
    positivity
  refine ⟨D',B,?_,?_⟩
  · filter_upwards [hCount,hGrad,hD,off_long_root_actual_clock_numbers,
      off_thin_positive_fresh_clock_bill q L,off_thin_positive_eventual_room L,
      off_short_release_deep_guard_live_lower,hB0,eventually_ge_atTop (12:ℕ)] with
      N hCount hGrad hD hNum hClock hLJ hLive hB hN
    intro i hi d hd
    let J := longInjectiveMiddleLogCut N 10
    let A (G : Graph) := |offThinPositiveFreshNativeScore N d J L G base|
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
    let μ := 6*h/((N:ℝ)*p)
    let S := degreeGateNormHorizon h
    let ε := offThinPositiveGeometryError N i q
    let η := 20000*((J+1:ℕ):ℝ)*((N:ℝ)^offLongRootV)^3*longInjectiveDelta N i
    let W := offThinPositiveRetainedClockBound S J L+(ε+η*(1+ε))*(S*Real.exp (2*S))
    have hSharp := hg.2.1.1
    have hI : i≤sharedBFLH N := hSharp.1
    obtain ⟨h₁,hδ,_,_,hS,_,_,_,_,_⟩ := hNum i hI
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
    obtain ⟨hα,hβ,hγ,hε,hClock'⟩ := hClock i hI
    have hClockW : W≤13*(N:ℝ)^g*Real.sqrt h := hClock'
    have hW : 0≤W := by unfold W offThinPositiveRetainedClockBound η; positivity
    have hRelative (e : Edge) (he : e∈G.toFinset) (w : OffThinForkLayout)
        (hw : w∈offThinForkLongRetained J L) :
        |((offThinPositiveFreshRootRoster N d J G base e w).card:ℝ)-
          μ*h^(offThinForkTotal w+1)*2^w.1|≤ε*(μ*h^(offThinForkTotal w+1)*2^w.1) := by
      rcases w with ⟨k,a,b'⟩
      have hWl := (off_thin_fork_long_retained_mem J L (k,a,b')).mp hw
      change k+a+b'+1≤J ∧ (L<a ∨ L<b') at hWl
      exact hCount i G hg base hα hβ hγ e he k a b' (by omega) (by omega) (by omega) d hDepth
    have hPrice := off_thin_positive_fresh_host_abs_price N i d L G base
      (hD i G hg d hD') hLJ μ ε (C*Real.sqrt (N:ℝ)*(N:ℝ)^(-b)) (by unfold μ; positivity)
      hε (by positivity) hh hδ (fun e _=>hGrad r i G hg.2.2 base e) hRelative
    exact off_thin_positive_fresh_host_normalize N i hN hi'.le G base J d L C 13 b g W
      hC.le (by norm_num) hW hm hOffer hPrice hClockW
  · apply squeeze_zero' _ _ (off_long_root_native_harmonic_small (18*C*13) (b-g) (by positivity) hGain)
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
