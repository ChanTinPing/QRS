module

public import TrueFourCycleThinEmptyFreshLongPrice
public import TrueFourCycleThinPositiveNormalize
public import TrueFourCycleIndependentOffNativeTrueLongRootForkSharpGradient
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- Native signed first sum at each root, then the true physical
weight and live normalization. The arm/layout filters are disjoint
by the two literal native word lengths. -/
theorem off_thin_empty_fresh_long_host_price
    (N i d L : ℕ) (G : Graph) (base : Offer) (K U : ℝ)
    (hK : 0≤K) (_hU : 0≤U) (hN : 0<N) (_hh : 0<sharedBFLD N i) (hp : 0<sharedBFLp N i) :
    let J := longInjectiveMiddleLogCut N 10
    let h := sharedBFLD N i
    let d₀ := (N:ℝ)*sharedBFLp N i
    let Q := degreeGateModelQ h 1
    let R := offNativeRootForkLongLengths J L
    let T := liveProposals (physicalCompleteOffers N) G
    (∀ e∈G.toFinset,|offShortReleaseActualGradient N base G e|≤K) →
    (∀ dial∈Icc (0:ℝ) 1,∀ e∈G.toFinset,
      |∑ p∈R,∑ z∈(offThinEmptyCell N d p.1 p.2 G base false).filter (fun z=>z.1=e),
        degreeGateNativeMarkedCoefficient N d G 1 dial z|≤Q*(6*h/d₀)*U) →
    |offThinEmptyFreshLongScore N d J L G base|≤(G.toFinset.card:ℝ)*K*Q*(6*h/d₀)*U/(2*T.card) := by
  intro J h d₀ Q R T hGrad hRoot
  let A (p : ℕ×ℕ) := offThinEmptyCell N d p.1 p.2 G base false
  let v (b : ℝ) (z : DegreeGateHostMarkedObject) := degreeGateNativeMarkedCoefficient N d G 1 b z
  let g := offShortReleaseActualGradient N base G
  let F (b : ℝ) := (∑ z∈offThinEmptyFreshLongBank N d J L G base,g z.1*v b z)/(T.card:ℝ)
  let X := (G.toFinset.card:ℝ)*K*Q*(6*h/d₀)*U/(T.card:ℝ)
  have hQ : 0≤Q := by unfold Q degreeGateModelQ; positivity
  have hd₀ : 0<d₀ := mul_pos (by exact_mod_cast hN) hp
  have hCell (p : ℕ×ℕ) (z : DegreeGateHostMarkedObject) (hz : z∈A p) :
      z∈degreeGateNativeMarkedSector N d p.1 p.2 0 G :=
    ((off_thin_empty_cell_mem N d p.1 p.2 G base false z).mp hz).choose
  have hDis (p q : ℕ×ℕ) (hNe : p≠q) : Disjoint (A p) (A q) := by
    apply Finset.disjoint_left.mpr
    intro z hp hq
    obtain ⟨hL,hR,_⟩ := off_thin_empty_cell_coords N d p.1 p.2 G z (hCell p z hp)
    obtain ⟨hL',hR',_⟩ := off_thin_empty_cell_coords N d q.1 q.2 G z (hCell q z hq)
    exact hNe (Prod.ext (hL.symm.trans hL') (hR.symm.trans hR'))
  have hCont : Continuous F := by
    unfold F
    exact (continuous_finset_sum _ (fun z _=>continuous_const.mul
      (longInjective_native_mark_dial_continuous N d G 1 z))).div_const _
  have hBound (b : ℝ) (hb : b∈Icc (0:ℝ) 1) : |F b|≤X := by
    have hFiber (p : ℕ×ℕ) : (∑ z∈A p,g z.1*v b z)=
        ∑ e∈G.toFinset,g e*(∑ z∈(A p).filter (fun z=>z.1=e),v b z) := by
      rw [←Finset.sum_fiberwise_of_maps_to (g:=fun z : DegreeGateHostMarkedObject=>z.1)
        (fun z hz=>(off_thin_native_cell_live_keys N d _ _ _ G z (hCell p z hz)).1)]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun z hz=>by rw [(Finset.mem_filter.mp hz).2])
    unfold F X offThinEmptyFreshLongBank
    rw [abs_div,Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Finset.sum_biUnion (fun p _ q _ hpq=>hDis p q hpq)]
    change |∑ p∈R,∑ z∈A p,g z.1*v b z|≤_
    simp_rw [hFiber]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ ∑ _e∈G.toFinset,K*(Q*(6*h/d₀)*U) := by
        exact Finset.sum_le_sum (fun e he=>mul_le_mul (hGrad e he) (hRoot b hb e he)
          (abs_nonneg _) hK)
      _ = _ := by simp [nsmul_eq_mul]; ring
  rw [off_thin_empty_fresh_long_score_exact N d J L G base]
  change |∫ b in (0:ℝ)..1,(1-b)*F b|≤_
  refine (off_thin_integrated_signed_abs_half F hCont X hBound).trans_eq ?_
  unfold X
  rw [div_div,mul_comm (T.card:ℝ) (2:ℝ)]

private theorem off_thin_empty_fresh_long_window (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,2*L≤longInjectiveMiddleLogCut N 10 := by
  let C := (36*Real.exp 2+10)/Real.log 2
  have hC : 0<C := by unfold C; exact div_pos (by positivity) (Real.log_pos (by norm_num))
  have hL : Tendsto (fun N : ℕ=>Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hL.eventually_ge_atTop ((2*(L:ℝ))/C)] with N hN
  have h : 2*(L:ℝ)≤C*Real.log (N:ℝ) := by
    rw [mul_comm C]
    exact (div_le_iff₀ hC).mp hN
  exact_mod_cast h.trans (Nat.le_ceil (C*Real.log (N:ℝ)))

/-- The actual zero-common long fresh sector has a signed all-depth
absolute annealed payment on the same accepted law and thin interval. -/
theorem off_thin_empty_fresh_long_actual_abs_annealed (r : ℕ) (base : Offer) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ (D : ℕ→ℕ→ℕ) (B : ℕ→ℕ→ℝ),
      (∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∀ d≥D N i,
        ordinaryJointThinChargeMean r N i
          (fun G=>|offThinEmptyFreshLongScore N d (longInjectiveMiddleLogCut N 10) L G base|)≤B N i) ∧
      Tendsto (fun N : ℕ=>(∑ i∈ordinaryThinBand N,B N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  obtain ⟨q,hCount⟩ := off_thin_empty_fresh_native_card_schedule r
  obtain ⟨C,hC,hGrad⟩ := off_long_root_sharp_actual_gradient
  obtain ⟨D,hD⟩ := off_thin_atom_clean_actual_coefficient_schedule r
  let b := longInjectiveGradGain
  let g := 3*b/8
  have hb : 0<b := div_pos terminalUniformDegreeExponent_pos (by norm_num)
  have hGain : 0<b-g := by unfold g; linarith
  refine ⟨max 3 (2*(q+1)),?_⟩
  intro L hL
  let D' (N i : ℕ) := max (D N i) (longInjectiveMiddleLogCut N 10+1)
  let B : ℕ→ℕ→ℝ := offLongRootNativeHarmonic (18*C*4) (b-g)
  have hB0 : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,0≤B N i := by
    filter_upwards [off_short_release_actual_harmonic_grid] with N hGrid
    intro i hi
    have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi.le
    have hm : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hiR,hGrid.1]
    unfold B offLongRootNativeHarmonic
    positivity
  refine ⟨D',B,?_,?_⟩
  · filter_upwards [hCount,hGrad,hD,off_long_root_actual_clock_numbers,off_thin_positive_fresh_clock_bill q L,
      off_long_root_actual_whole_clock_bill q L,off_thin_empty_fresh_long_window L,
      off_short_release_deep_guard_live_lower,hB0,eventually_ge_atTop (12:ℕ)] with
      N hCount hGrad hD hNum hClock hBill hJL hLive hB hN
    intro i hi d hd
    let J := longInjectiveMiddleLogCut N 10
    let A (G : Graph) := |offThinEmptyFreshLongScore N d J L G base|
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
    let U := 4*(N:ℝ)^g*Real.sqrt h
    let E := offLongRootGeomError N i q
    have hSharp := hg.2.1.1
    have hI : i≤sharedBFLH N := hSharp.1
    obtain ⟨h₁,hδ,_,_,_,_,_,_,_,_⟩ := hNum i hI
    have hh : 0<h := zero_lt_one.trans_le h₁
    have hp : 0<p := longInjective_density_pos hN hI
    have hd₀ : 0<d₀ := mul_pos (by exact_mod_cast (show 0<N by omega)) hp
    have hRows := sharedBFL_state_live hN (by norm_num [canonicalBFLM]) (by norm_num [canonicalBFLM]) hSharp
    have hm : 0<(G.toFinset.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hRows.2.2.1
    have hMass : (G.toFinset.card:ℝ)=lowerCommonM₀ N-3*(i:ℝ) := by
      rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
      exact hRows.2.1
    have hOffer : (G.toFinset.card:ℝ)*h/6≤((liveProposals (physicalCompleteOffers N) G).card:ℝ) := by
      rw [hMass]
      exact hLive i G hg.1.1
    have hErr := (hClock i hI).2.1
    have hE : 0≤E := by
      have hLog := Real.log_nonneg (show 1≤(N:ℝ) by exact_mod_cast (show 1≤N by omega))
      unfold E offLongRootGeomError longInjectiveLinkWindowError longInjectiveLinkBaseError longInjectiveDegreeRelative longInjectiveDegreeThreshold
      positivity
    have hR (dial : ℝ) (hDial : dial∈Icc (0:ℝ) 1) (e : Edge) (he : e∈G.toFinset) :
        |∑ w∈offNativeRootForkLongLengths J L,
          ∑ z∈(offThinEmptyCell N d w.1 w.2 G base false).filter (fun z=>z.1=e),
            degreeGateNativeMarkedCoefficient N d G 1 dial z|≤degreeGateModelQ h 1*(6*h/d₀)*U := by
      have H := off_thin_empty_fresh_long_root_price N i d L G base e (hD i G hg d hD')
        dial hDial (2*h/d₀) E (by positivity) hE hh hδ hJL (fun w hw=>by
          obtain ⟨hJ,hOutside⟩ := (off_thin_empty_old_long_lengths_mem J L w).mp hw
          exact hCount i G hg base hErr e he w.1 w.2 (by omega) hJ d hDepth)
      refine H.trans ?_
      calc
        _ ≤ (degreeGateModelQ h 1*(2*h/d₀)*3)*U := by
          apply mul_le_mul_of_nonneg_left _ (by unfold degreeGateModelQ; positivity)
          exact hBill i hI
        _ = _ := by ring
    have hValue := off_thin_empty_fresh_long_host_price N i d L G base K U (by unfold K; positivity)
      (by unfold U; positivity) (by omega) hh hp (fun e _=>hGrad r i G hg.2.2 base e) hR
    exact off_thin_actual_ordinary_host_harmonic_normalize N i hN hi'.le G
      (offThinEmptyFreshLongScore N d J L G base) C 4 b g U hC.le (by norm_num) (by unfold U; positivity)
      hm hOffer hValue le_rfl
  · apply squeeze_zero' _ _ (off_long_root_native_harmonic_small (18*C*4) (b-g) (by positivity) hGain)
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
