module

public import TrueFourCycleThinEmptyShortScore
public import TrueFourCycleThinEmptyShortMoment
public import TrueFourCycleIndependentOffShortGuardedDialFubini
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Interval
noncomputable section

private theorem off_thin_empty_short_bill_full_harmonic (L : ℕ) :
    Tendsto (fun N : ℕ=>
      (∑ i∈range (lowerCommonSteps N),offThinEmptyShortBill L N i)/(N:ℝ)^(3/2:ℝ))
      atTop (𝓝 0) := by
  let c (N i : ℕ) := offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i
  let W (p : OffThinEmptyShortLayout L) (N i : ℕ) := (2*offShortTrueRootForkCoeffScale p.1.val p.2.val)*offShortOldStoppedWidth L p.1.val p.2.val N i
  have hCell (p : OffThinEmptyShortLayout L) :
      Tendsto (fun N : ℕ=>(∑ i∈range (lowerCommonSteps N),c N i*W p N i)/(N:ℝ)^(3/2:ℝ))
        atTop (𝓝 0) := by
    have h := (off_short_old_actual_harmonic L p.1.val p.2.val).const_mul (offShortTrueRootForkCoeffScale p.1.val p.2.val)
    rw [mul_zero] at h
    refine h.congr ?_
    intro N
    rw [←mul_div_assoc,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _=>by unfold c W; ring)
  have h := tendsto_finsetSum (Finset.univ : Finset (OffThinEmptyShortLayout L)) (fun p _=>hCell p)
  simp only [Finset.sum_const_zero] at h
  refine h.congr ?_
  intro N
  unfold offThinEmptyShortBill c W
  rw [←Finset.sum_div,Finset.sum_comm]

/-- Zero common history, either marked tip family, at the true thin stop. -/
theorem off_thin_empty_short_actual_abs_annealed
    (r L : ℕ) (base : Offer) (old : Bool) :
    ∃ D : ℕ→ℕ→ℕ,
      (∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∀ d≥D N i,
        ordinaryJointThinChargeMean r N i
          (fun G=>|offThinEmptyShortScore N d (longInjectiveMiddleLogCut N 10) L G base old|)≤
            offThinEmptyShortBill L N i) ∧
      Tendsto (fun N : ℕ=>
        (∑ i∈ordinaryThinBand N,offThinEmptyShortBill L N i)/(N:ℝ)^(3/2:ℝ))
        atTop (𝓝 0) := by
  let ready (N i D : ℕ) : Prop :=
    ∀ (p : OffThinEmptyShortLayout L) (d : ℕ),d≥D→∀ dial∈Icc (0:ℝ) 1,
      guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
        (fun G=>∑ z∈offThinEmptyCell N d p.1.val p.2.val G base old,
          |degreeGateNativeMarkedCoefficient N d G 1 dial z|)
        i 0 (physicalCompleteGraph N)≤
          (2*offShortTrueRootForkCoeffScale p.1.val p.2.val)*offShortOldStoppedWidth L p.1.val p.2.val N i
  have hReady : ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∃ D,ready N i D := by
    filter_upwards [Filter.eventually_all.mpr (fun ab : OffThinEmptyShortLayout L=>
      off_thin_empty_short_stopped_moment L ab.1.val ab.2.val old)] with N hN
    intro i hi
    let W (ab : OffThinEmptyShortLayout L) := (hN ab i hi).choose+ab.1.val+ab.2.val+1
    refine ⟨(Finset.univ : Finset (OffThinEmptyShortLayout L)).sup W,?_⟩
    intro p d hd dial hDial
    have hDepth : W p≤d := (Finset.le_sup (Finset.mem_univ p)).trans hd
    exact (hN p i hi).choose_spec d (by dsimp [W] at hDepth; omega) base dial hDial
  let D (N i : ℕ) := if h : ∃ D,ready N i D then h.choose else 0
  have hBill0 : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,
      0≤offThinEmptyShortBill L N i := by
    filter_upwards [off_short_release_actual_harmonic_grid,eventually_ge_atTop (12:ℕ)] with N hGrid hN
    intro i hi
    have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi.le
    have hm : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hiR,hGrid.1]
    have hI : i≤actualCut offDeepEta N := by have H := hi.le; norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at H ⊢; exact H
    have hLo := (wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
      (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hI).2.2.1
    have hh : 0<wheelCutDensity N (lowerCommonM₀ N) i :=
      (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le hLo
    have hS : 0≤degreeGateNormHorizon (wheelCutDensity N (lowerCommonM₀ N) i) :=
      div_nonneg (Real.log_nonneg (by linarith only [hh])) (by norm_num)
    unfold offThinEmptyShortBill offShortTrueRootForkCoeffScale offShortReleaseGradientBound offShortReleaseLiveFloor
      offShortOldStoppedWidth bflSignedWeight wheelCutMass degreeGateModelQ
    positivity
  refine ⟨D,?_,?_⟩
  · filter_upwards [hReady,off_short_release_actual_gradient_bound,
      off_short_release_deep_guard_live_lower,off_short_release_actual_harmonic_grid,
      eventually_ge_atTop (12:ℕ)] with N hN hGrad hLive hGrid hN0
    intro i hi d hd
    let J := longInjectiveMiddleLogCut N 10
    let T := physicalCompleteOffers N
    let H := offLongRootJointGuard r N
    let C := offShortReleaseGradientBound N i
    let M := offShortReleaseLiveFloor N i
    let A (G : Graph) := offThinEmptyShortBank N d J L G base old
    let F (G : Graph) (b : ℝ) := (∑ z∈A G,offShortReleaseActualGradient N base G z.1*
      degreeGateNativeMarkedCoefficient N d G 1 b z)/
        ((liveProposals T G).card:ℝ)
    let U (p : OffThinEmptyShortLayout L) (G : Graph) (b : ℝ) :=
      ∑ z∈offThinEmptyCell N d p.1.val p.2.val G base old,
          |degreeGateNativeMarkedCoefficient N d G 1 b z|
    have hi' : i<lowerCommonSteps N := (mem_Ico.mp hi).2
    have hR : ready N i (D N i) := by
      have h := hN i hi'.le
      simpa only [D,dite_eq_left h] using h.choose_spec
    have hC : 0≤C := by unfold C offShortReleaseGradientBound bflSignedWeight; positivity
    have hM : 0<M := by
      have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi'.le
      have hm : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hiR,hGrid.1]
      have hI : i≤actualCut offDeepEta N := by have H := hi'.le; norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at H ⊢; exact H
      have hLo := (wheel_integerCut_corridor hN0 (show 0≤offDeepEta by norm_num [offDeepEta])
        (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hI).2.2.1
      have hh : 0<wheelCutDensity N (lowerCommonM₀ N) i :=
        (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le hLo
      unfold M offShortReleaseLiveFloor wheelCutMass
      positivity
    have hExact (G : Graph) : offThinEmptyShortScore N d J L G base old=
        ∫ b in (0:ℝ)..1,(1-b)*F G b :=
      off_thin_empty_short_score_exact N d J L G base old
    change ordinaryJointThinChargeMean r N i (fun G=>|offThinEmptyShortScore N d J L G base old|) ≤ _
    simp_rw [hExact]
    change guardedHostMean T H (fun G=>|∫ b in (0:ℝ)..1,(1-b)*F G b|) i 0
      (physicalCompleteGraph N)≤_
    apply off_native_guarded_integrated_cost_bound T H F
      (fun G=>by
        unfold F
        exact (continuous_finsetSum _ (fun z _=>continuous_const.mul
          (longInjective_native_mark_dial_continuous N d G 1 z))).div_const _)
      i 0 (physicalCompleteGraph N)
    intro b hb
    have hPt (G : Graph) (hg : H i G) : |F G b|≤(C/M)*∑ p : OffThinEmptyShortLayout L,U p G b := by
      let f := degreeGateNativeMarkedCoefficient N d G 1 b
      have hT : M≤((liveProposals T G).card:ℝ) := hLive i G hg.1.1
      have hAtoms : (∑ z∈A G,|f z|)≤∑ p : OffThinEmptyShortLayout L,U p G b := by
        refine (degree_gate_sum_biUnion_bound _ _ _ (fun _=>abs_nonneg _)).trans ?_
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro p hp _
        positivity
      have hNum :
          |∑ z∈A G,offShortReleaseActualGradient N base G z.1*f z|≤
            C*∑ p : OffThinEmptyShortLayout L,U p G b := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp only [abs_mul]
        exact (Finset.sum_le_sum (fun z hz=>mul_le_mul_of_nonneg_right
          (hGrad i G hg.1.1 base z.1) (abs_nonneg _))).trans
            (by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hAtoms hC)
      unfold F
      rw [abs_div,Nat.abs_cast]
      refine (div_le_div_of_nonneg_right hNum (Nat.cast_nonneg _)).trans
        ((div_le_div_of_nonneg_left ((abs_nonneg _).trans hNum) hM hT).trans_eq ?_)
      ring
    refine (degree_gate_guarded_mean_mono_terminal T H (fun G=>|F G b|)
      (fun G=>(C/M)*∑ p : OffThinEmptyShortLayout L,U p G b) i 0 (physicalCompleteGraph N)
      (fun G hg=>hPt G (by simpa only [Nat.zero_add] using hg))).trans ?_
    rw [guardedHostMean_mul]
    unfold T
    rw [offShortGuardedFiniteSum Finset.univ N i H]
    have hAtom (p : OffThinEmptyShortLayout L) :
        guardedHostMean T H (fun G=>U p G b) i 0 (physicalCompleteGraph N)≤
          (2*offShortTrueRootForkCoeffScale p.1.val p.2.val)*offShortOldStoppedWidth L p.1.val p.2.val N i :=
      (off_thin_guard_restrict_nonnegative T H (offShortReleaseGood N) (fun G=>U p G b)
        (fun G=>by unfold U; positivity) (fun _ _ h=>h.1) i 0 _).trans (hR p d hd b hb)
    unfold offThinEmptyShortBill
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _=>hAtom p)) (div_nonneg hC hM.le)
  · apply squeeze_zero' _ _ (off_thin_empty_short_bill_full_harmonic L)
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
