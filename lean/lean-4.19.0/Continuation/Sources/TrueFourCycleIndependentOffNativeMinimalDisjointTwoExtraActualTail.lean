module

public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoExtraHarmonic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Interval
noncomputable section

def offNativeMinimalTwoExtraDepthReady (equal : Bool) (L N i D : ℕ) (base : Offer) : Prop :=
    ∀ d≥D+offShortReleaseCutoff L N+1,∀ dial∈Icc (0:ℝ) 1,
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>offNativeMinimalTwoExtraStoppedScore equal N d L base G dial)
      i 0 (physicalCompleteGraph N)≤offNativeMinimalTwoExtraWidth L N i

def offNativeMinimalTwoExtraDepth (equal : Bool) (L N i : ℕ) (base : Offer) : ℕ :=
  (if h : ∃ D,offNativeMinimalTwoExtraDepthReady equal L N i D base then Classical.choose h else 0)+
    offShortReleaseCutoff L N+1

def offNativeMinimalTwoExtraActualScore (equal : Bool) (L : ℕ) (base : Offer) (N i : ℕ) (G : Graph) (dial : ℝ) : ℝ :=
  if actualCut (3/20:ℝ) N≤ i then
  let d := offNativeMinimalTwoExtraDepth equal L N i base
  ∑ u∈(range (offShortReleaseCutoff L N+1)).erase 0,∑ k∈range (u+1),∑ a∈range (u-k+1),
    offNativeRetainedDialScore N d G
      (offNativeMinimalTwoExtraActualRoster equal N d (k+a) (k+(u-k-a)) k G base)
      (offShortReleaseActualGradient N base G) dial
  else 0

/-- Actual growing formally disjoint nonminimal repeated sector, with both actual focus relations.
The proof uses the original marked coefficient and both ordered
arms. The conventional factor two here can be omitted when this
full ordered roster is used in the final derivative. -/
theorem off_native_minimal_two_extra_actual_absolute_tail
    (equal : Bool) (L : ℕ) (base : Offer) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      (ε*(N:ℝ)^(3/2:ℝ) <
        |∑ i∈range (lowerCommonSteps N),∫ dial in (0:ℝ)..1,
          (1-dial)*offNativeMinimalTwoExtraActualScore equal L base N i
            (offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z) dial|))) atTop (𝓝 0) := by
  let C := offShortReleaseGradientBound
  let M := offShortReleaseLiveFloor
  let W (N i : ℕ) := offNativeTwoExtraBandWidth L N i
  let F := offNativeMinimalTwoExtraActualScore equal L base
  have hSum : Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),
        (2*C N i/M N i)*W N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
    exact off_native_minimal_two_extra_actual_harmonic L
  refine off_short_old_accepted_integrated_absolute_tail offShortReleaseGood F
    (fun N i=>(2*C N i/M N i)*W N i) ?_ ?_
    hSum off_short_release_actual_guard_failure ε hε
  · intro N i G
    unfold F offNativeMinimalTwoExtraActualScore
    by_cases hBand : actualCut (3/20:ℝ) N≤ i
    · simp only [ite_eq_left hBand]
      apply continuous_finsetSum
      intro u _
      apply continuous_finsetSum
      intro k _
      apply continuous_finsetSum
      intro a _
      let d := offNativeMinimalTwoExtraDepth equal L N i base
      let A := offNativeMinimalTwoExtraActualRoster equal N d (k+a) (k+(u-k-a)) k G base
      change Continuous (fun dial => offNativeRetainedDialScore N d G A (offShortReleaseActualGradient N base G) dial)
      simp only [offNativeRetainedDialScore,mul_div_assoc]
      exact (continuous_const : Continuous (fun _ : ℝ => (2:ℝ))).mul
        (off_native_retained_signed_dial_continuous N d G A (offShortReleaseActualGradient N base G) 1)
    · simp only [ite_eq_right hBand]
      exact continuous_const
  · filter_upwards [off_native_minimal_two_extra_actual_stopped_all equal L base,
      off_short_release_actual_gradient_bound,off_short_release_deep_guard_live_lower,
      off_short_release_actual_harmonic_grid,eventually_ge_atTop (12:ℕ)] with N hMom hGrad hLive hGrid hN
    intro i hi dial hDial
    by_cases hBand : actualCut (3/20:ℝ) N≤ i
    ·
      let d := offNativeMinimalTwoExtraDepth equal L N i base
      have hReady : ∃ D,offNativeMinimalTwoExtraDepthReady equal L N i D base := hMom i hi.le
      have hd : Classical.choose hReady+offShortReleaseCutoff L N+1≤d := by
        unfold d offNativeMinimalTwoExtraDepth
        rw [dite_eq_left hReady]
      have hWidth := Classical.choose_spec hReady d hd dial hDial
      have hc : 0≤C N i := by unfold C offShortReleaseGradientBound bflSignedWeight; positivity
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      have hp : 0<h := by
        have hi' : i≤actualCut offDeepEta N := by
          have hEta : sharedCutEta=offDeepEta := by norm_num [sharedCutEta,offDeepEta]
          rw [←hEta]
          exact hi.le
        have hLo := (wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
          (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi').2.2.1
        exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le hLo
      have hm : 0<M N i := by
        have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi.le
        have hm' : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hGrid.1,hiR]
        change 0<(lowerCommonM₀ N-3*(i:ℝ))*h/6
        positivity
      let A (G : Graph) (u k a : ℕ) := offNativeMinimalTwoExtraActualRoster equal N d (k+a) (k+(u-k-a)) k G base
      let U (G : Graph) := offNativeMinimalTwoExtraStoppedScore equal N d L base G dial
      refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
        (offShortReleaseGood N) _ (fun G=>(2*C N i/M N i)*U G) 0 i (physicalCompleteGraph N) ?_).trans ?_
      · intro G hg
        have hG : offShortReleaseGood N i G := by simpa using hg
        change _ ≤ (2*C N i/M N i)*U G
        unfold F offNativeMinimalTwoExtraActualScore U offNativeMinimalTwoExtraStoppedScore
        rw [ite_eq_left hBand]
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _=>?_ )
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _=>?_ )
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _=>?_ )
        have he : ∀ z∈A G u k a,z.1∈G.toFinset := by
          intro z hz
          have hz' := off_native_minimal_two_extra_actual_roster_subset equal N d (k+a) (k+(u-k-a)) k G base hz
          obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp hz'
          obtain ⟨_,_,hObj⟩ := Finset.mem_image.mp hx
          rw [←congrArg Prod.fst hObj]
          exact List.mem_toFinset.mpr (Finset.mem_filter.mp he).2
        have hRow := off_short_native_signed_row_gradient N d G (A G u k a) G.toFinset
          (offShortReleaseActualGradient N base G) dial (C N i) (M N i)
          hc hm (hLive i G hG.1) he (fun e _=>hGrad i G hG.1 base e)
        refine hRow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        calc
          _ ≤ ∑ e∈G.toFinset,∑ z∈(A G u k a).filter (fun z=>z.1=e),
            |degreeGateNativeMarkedCoefficient N d G 1 dial z| :=
            Finset.sum_le_sum fun _ _=>Finset.abs_sum_le_sum_abs _ _
          _ = _ := Finset.sum_fiberwise_of_maps_to he _
      · rw [guardedHostMean_mul]
        exact mul_le_mul_of_nonneg_left (by
          simpa only [W,offNativeTwoExtraBandWidth,ite_eq_left hBand] using hWidth) (by positivity)

    · simp [F,W,offNativeMinimalTwoExtraActualScore,offNativeTwoExtraBandWidth,hBand]
      exact le_of_eq (by
        simpa only [zero_mul] using guardedHostMean_mul (physicalCompleteOffers N)
          (offShortReleaseGood N) (fun _ => 1) 0 i 0 (physicalCompleteGraph N))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
