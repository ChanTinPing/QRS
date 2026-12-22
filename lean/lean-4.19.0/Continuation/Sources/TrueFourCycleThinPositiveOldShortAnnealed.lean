module

public import TrueFourCycleThinPositiveOldRoster
public import TrueFourCycleIndependentOffShortSoleAliasActualOldHarmonic
public import TrueFourCycleIndependentOffShortGuardedDialFubini
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Interval
noncomputable section

abbrev OffThinOldShortCell (L : ℕ) := (Fin (L+1)×Fin (L+1))×Bool

def offThinPositiveOldShortScore (N d J L : ℕ) (G : Graph) (base : Offer) : ℝ :=
  offThinPositiveOldSignedScore N d G base (offThinForkShortRetained J L)

def offThinPositiveOldShortBill (L N i : ℕ) : ℝ :=
  ∑ p : OffThinOldShortCell L,
    (offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
      offShortOldStoppedWidth L p.1.1.val p.1.2.val N i

private theorem off_thin_old_short_atoms_subset
    (N d J L : ℕ) (G : Graph) (base : Offer) (hJ : J≤offShortReleaseCutoff L N) :
    offThinPositiveOldBank N d G base (offThinForkShortRetained J L)⊆
      (Finset.univ : Finset (OffThinOldShortCell L)).biUnion fun p=>
        (range (offShortReleaseCutoff L N)).biUnion fun k=>
          offShortActualOldSelected N d k p.1.1.val p.1.2.val L 0 G base p.2 := by
  intro z hz
  obtain ⟨⟨k,a,b⟩,hw,hz'⟩ := Finset.mem_biUnion.mp hz
  have h := (off_thin_fork_short_retained_mem J L (k,a,b)).mp hw
  change k+a+b+1≤J ∧ a≤L ∧ b≤L at h
  obtain ⟨s,hSelected⟩ :=
    (off_thin_positive_old_cell_source_selector N d k a b L G base (by omega) h.2.1 h.2.2 z).mp hz'
  let p : OffThinOldShortCell L := ((⟨a,by omega⟩,⟨b,by omega⟩),s)
  exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,Finset.mem_biUnion.mpr
    ⟨k,Finset.mem_range.mpr (by omega),hSelected⟩⟩

private theorem off_thin_old_short_bill_full_harmonic (L : ℕ) :
    Tendsto (fun N : ℕ=>
      (∑ i∈range (lowerCommonSteps N),offThinPositiveOldShortBill L N i)/(N:ℝ)^(3/2:ℝ))
      atTop (𝓝 0) := by
  let c (N i : ℕ) := offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i
  let W (p : OffThinOldShortCell L) (N i : ℕ) := offShortOldStoppedWidth L p.1.1.val p.1.2.val N i
  have hCell (p : OffThinOldShortCell L) :
      Tendsto (fun N : ℕ=>(∑ i∈range (lowerCommonSteps N),c N i*W p N i)/(N:ℝ)^(3/2:ℝ))
        atTop (𝓝 0) := by
    have h := (off_short_old_actual_harmonic L p.1.1.val p.1.2.val).const_mul (1/2:ℝ)
    rw [mul_zero] at h
    refine h.congr ?_
    intro N
    rw [←mul_div_assoc,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _=>by unfold c W; ring)
  have h := tendsto_finsetSum (Finset.univ : Finset (OffThinOldShortCell L)) (fun p _=>hCell p)
  simp only [Finset.sum_const_zero] at h
  refine h.congr ?_
  intro N
  unfold offThinPositiveOldShortBill c W
  rw [←Finset.sum_div,Finset.sum_comm]

/-- The archived all-depth absolute atom width pays the exact short
old-tip sector on the stronger accepted guard. Restricting the
cutoff uses the nonnegative atom sum before any signed contraction. -/
theorem off_thin_positive_old_short_actual_abs_annealed
    (r L : ℕ) (base : Offer) :
    ∃ D : ℕ→ℕ→ℕ,
      (∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∀ d≥D N i,
        ordinaryJointThinChargeMean r N i
          (fun G=>|offThinPositiveOldShortScore N d (longInjectiveMiddleLogCut N 10) L G base|)≤
            offThinPositiveOldShortBill L N i) ∧
      Tendsto (fun N : ℕ=>
        (∑ i∈ordinaryThinBand N,offThinPositiveOldShortBill L N i)/(N:ℝ)^(3/2:ℝ))
        atTop (𝓝 0) := by
  let ready (N i D : ℕ) : Prop :=
    ∀ (p : OffThinOldShortCell L) (d : ℕ),d≥D→∀ dial∈Icc (0:ℝ) 1,
      guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
        (fun G=>∑ k∈range (offShortReleaseCutoff L N),
          ∑ z∈offShortActualOldSelected N d k p.1.1.val p.1.2.val L 0 G base p.2,
            |degreeGateNativeMarkedCoefficient N d G 1 dial z|)
        i 0 (physicalCompleteGraph N)≤offShortOldStoppedWidth L p.1.1.val p.1.2.val N i
  have hReady : ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∃ D,ready N i D := by
    filter_upwards [Filter.eventually_all.mpr (fun ab : Fin (L+1)×Fin (L+1)=>
      off_short_old_actual_selected_stopped_moment L 0 ab.1.val ab.2.val base)] with N hN
    intro i hi
    let W (ab : Fin (L+1)×Fin (L+1)) := (hN ab i hi).choose+offShortReleaseCutoff L N+1
    refine ⟨(Finset.univ : Finset (Fin (L+1)×Fin (L+1))).sup W,?_⟩
    intro p d hd dial hDial
    have hDepth : W p.1≤d := (Finset.le_sup (Finset.mem_univ p.1)).trans hd
    exact (hN p.1 i hi).choose_spec d hDepth p.2 dial hDial
  let D (N i : ℕ) := if h : ∃ D,ready N i D then h.choose else 0
  have hBill0 : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,
      0≤offThinPositiveOldShortBill L N i := by
    filter_upwards [off_short_release_actual_harmonic_grid,eventually_ge_atTop (12:ℕ)] with N hGrid hN
    intro i hi
    have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi.le
    have hm : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hiR,hGrid.1]
    have hI : i≤actualCut offDeepEta N := by rw [show offDeepEta=sharedCutEta by norm_num [offDeepEta,sharedCutEta] ]; exact hi.le
    have hLo := (wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
      (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hI).2.2.1
    have hh : 0<wheelCutDensity N (lowerCommonM₀ N) i :=
      (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le hLo
    have hS : 0 ≤ degreeGateNormHorizon (wheelCutDensity N (lowerCommonM₀ N) i) :=
      div_nonneg (Real.log_nonneg (by linarith only [hh])) (by norm_num)
    unfold offThinPositiveOldShortBill offShortReleaseGradientBound offShortReleaseLiveFloor
      offShortOldStoppedWidth bflSignedWeight wheelCutMass degreeGateModelQ
    positivity
  refine ⟨D,?_,?_⟩
  · filter_upwards [hReady,off_thin_native_log_cut_le_old L,off_short_release_actual_gradient_bound,
      off_short_release_deep_guard_live_lower,off_short_release_actual_harmonic_grid,
      eventually_ge_atTop (12:ℕ)] with N hN hJ hGrad hLive hGrid hN0
    intro i hi d hd
    let J := longInjectiveMiddleLogCut N 10
    let T := physicalCompleteOffers N
    let H := offLongRootJointGuard r N
    let C := offShortReleaseGradientBound N i
    let M := offShortReleaseLiveFloor N i
    let A (G : Graph) := offThinPositiveOldBank N d G base (offThinForkShortRetained J L)
    let F (G : Graph) (b : ℝ) := (∑ z∈A G,offShortReleaseActualGradient N base G z.1*
      degreeGateNativeMarkedCoefficient N d G 1 b z)/
        ((liveProposals T G).card:ℝ)
    let U (p : OffThinOldShortCell L) (G : Graph) (b : ℝ) :=
      ∑ k∈range (offShortReleaseCutoff L N),
        ∑ z∈offShortActualOldSelected N d k p.1.1.val p.1.2.val L 0 G base p.2,
          |degreeGateNativeMarkedCoefficient N d G 1 b z|
    have hi' : i<lowerCommonSteps N := (mem_Ico.mp hi).2
    have hR : ready N i (D N i) := by
      have h := hN i hi'.le
      simpa only [D,dite_eq_left h] using h.choose_spec
    have hC : 0≤C := by unfold C offShortReleaseGradientBound bflSignedWeight; positivity
    have hM : 0<M := by
      have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi'.le
      have hm : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hiR,hGrid.1]
      have hI : i≤actualCut offDeepEta N := by rw [show offDeepEta=sharedCutEta by norm_num [offDeepEta,sharedCutEta] ]; exact hi'.le
      have hLo := (wheel_integerCut_corridor hN0 (show 0≤offDeepEta by norm_num [offDeepEta])
        (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hI).2.2.1
      have hh : 0<wheelCutDensity N (lowerCommonM₀ N) i :=
        (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le hLo
      unfold M offShortReleaseLiveFloor wheelCutMass
      positivity
    have hExact (G : Graph) : offThinPositiveOldShortScore N d J L G base=
        ∫ b in (0:ℝ)..1,(1-b)*F G b :=
      off_thin_positive_old_signed_score_exact N d G base _ (off_thin_fork_short_retained_swap J L)
    change guardedHostMean T H (fun G=>|offThinPositiveOldShortScore N d J L G base|) i 0 (physicalCompleteGraph N) ≤ _
    simp_rw [hExact]
    apply off_native_guarded_integrated_cost_bound T H F
      (fun G=>by
        unfold F
        exact (continuous_finsetSum _ (fun z _=>continuous_const.mul
          (longInjective_native_mark_dial_continuous N d G 1 z))).div_const _)
      i 0 (physicalCompleteGraph N)
    intro b hb
    have hPt (G : Graph) (hg : H i G) : |F G b|≤(C/M)*∑ p : OffThinOldShortCell L,U p G b := by
      let f := degreeGateNativeMarkedCoefficient N d G 1 b
      have hT : M≤((liveProposals T G).card:ℝ) := hLive i G hg.1.1
      have hRoot (z : DegreeGateHostMarkedObject) (hz : z∈A G) : z.1∈G.toFinset := by
        obtain ⟨w,_,hZ⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨hK,_⟩ := (off_thin_positive_old_cell_mem N d G base w z).mp hZ
        exact (off_thin_native_cell_live_keys N d _ _ _ G z hK).1
      have hAtoms : (∑ z∈A G,|f z|)≤∑ p : OffThinOldShortCell L,U p G b := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          (off_thin_old_short_atoms_subset N d J L G base hJ) (fun _ _ _=>abs_nonneg _)).trans ?_
        refine (degree_gate_sum_biUnion_bound _ _ _ (fun _=>abs_nonneg _)).trans ?_
        exact Finset.sum_le_sum (fun _ _=>degree_gate_sum_biUnion_bound _ _ _ (fun _=>abs_nonneg _))
      have hNum :
          |∑ z∈A G,offShortReleaseActualGradient N base G z.1*f z|≤
            C*∑ p : OffThinOldShortCell L,U p G b := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp only [abs_mul]
        exact (Finset.sum_le_sum (fun z hz=>mul_le_mul_of_nonneg_right
          (hGrad i G hg.1.1 base z.1) (abs_nonneg _))).trans
            (by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hAtoms hC)
      unfold F
      rw [abs_div,Nat.abs_cast]
      refine (div_le_div_of_nonneg_right hNum (Nat.cast_nonneg _)).trans
        ((div_le_div_of_nonneg_left (by positivity) hM hT).trans_eq ?_)
      ring
    refine (degree_gate_guarded_mean_mono_terminal T H (fun G=>|F G b|)
      (fun G=>(C/M)*∑ p : OffThinOldShortCell L,U p G b) i 0 (physicalCompleteGraph N)
      (fun G hg=>hPt G (by simpa only [Nat.zero_add] using hg))).trans ?_
    rw [guardedHostMean_mul,offShortGuardedFiniteSum Finset.univ N i H]
    have hAtom (p : OffThinOldShortCell L) :
        guardedHostMean T H (fun G=>U p G b) i 0 (physicalCompleteGraph N)≤
          offShortOldStoppedWidth L p.1.1.val p.1.2.val N i :=
      (off_thin_guard_restrict_nonnegative T H (offShortReleaseGood N) (fun G=>U p G b)
        (fun G=>by unfold U; positivity) (fun _ _ h=>h.1) i 0 _).trans (hR p d hd b hb)
    unfold offThinPositiveOldShortBill
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _=>hAtom p)) (div_nonneg hC hM.le)
  · apply squeeze_zero' _ _ (off_thin_old_short_bill_full_harmonic L)
    · filter_upwards [hBill0] with N hB
      exact div_nonneg (Finset.sum_nonneg (fun i hi=>hB i (mem_Ico.mp hi).2))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · filter_upwards [hBill0] with N hB
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact mem_range.mpr (mem_Ico.mp hi).2
      · intro i hi _
        exact hB i (mem_range.mp hi)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
