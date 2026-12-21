module

public import TrueFourCycleIndependentOffNativeNestedActualHarmonic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Interval
noncomputable section

private def offNativeNestedLeftDepthReady (L N i D : ℕ) : Prop :=
    ∀ d≥D+offShortReleaseCutoff L N+1,∀ dial∈Icc (0:ℝ) 1,
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ r∈range (offShortReleaseCutoff L N+1),∑ l∈range r,
        ∑ z∈offNativeNestedLeftRoster N d l r l G,
          |degreeGateNativeMarkedCoefficient N d G 1 dial z|)
      i 0 (physicalCompleteGraph N)≤offNativeNestedLeftStoppedWidth L N i

def offNativeNestedLeftDepth (L N i : ℕ) : ℕ :=
  (if h : ∃ D,offNativeNestedLeftDepthReady L N i D then Classical.choose h else 0)+
    offShortReleaseCutoff L N+1

def offNativeNestedLeftActualScore (L : ℕ) (base : Offer) (N i : ℕ)
    (G : Graph) (dial : ℝ) : ℝ :=
  let d := offNativeNestedLeftDepth L N i
  ∑ r∈range (offShortReleaseCutoff L N+1),∑ l∈range r,
    offNativeRetainedDialScore N d G (offNativeNestedLeftRoster N d l r l G)
      (offShortReleaseActualGradient N base G) dial

/-- The original ordered left-nested sector on the growing retained
grid has negligible absolute integrated score. Unlike fixed-depth
bounds, this includes every l<r≤2L+ceil(log² N). -/
theorem off_native_nested_left_actual_absolute_tail
    (L : ℕ) (base : Offer) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      (ε*(N:ℝ)^(3/2:ℝ) <
        |∑ i∈range (lowerCommonSteps N),∫ dial in (0:ℝ)..1,
          (1-dial)*offNativeNestedLeftActualScore L base N i
            (offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z) dial|))) atTop (𝓝 0) := by
  let C := offShortReleaseGradientBound
  let M := offShortReleaseLiveFloor
  let W := offNativeNestedLeftStoppedWidth L
  let F := offNativeNestedLeftActualScore L base
  refine off_short_old_accepted_integrated_absolute_tail offShortReleaseGood F
    (fun N i=>(2*C N i/M N i)*W N i) ?_ ?_
    (off_native_nested_left_actual_harmonic L) off_short_release_actual_guard_failure ε hε
  · intro N i G
    unfold F offNativeNestedLeftActualScore
    apply continuous_finset_sum
    intro r _
    apply continuous_finset_sum
    intro l _
    let d := offNativeNestedLeftDepth L N i
    let A := offNativeNestedLeftRoster N d l r l G
    change Continuous (fun dial => offNativeRetainedDialScore N d G A (offShortReleaseActualGradient N base G) dial)
    simpa only [offNativeRetainedDialScore,mul_div_assoc] using
      ((continuous_const : Continuous (fun _ : ℝ => (2:ℝ))).mul
        (off_native_retained_signed_dial_continuous N d G A (offShortReleaseActualGradient N base G) 1))
  · filter_upwards [off_native_nested_left_actual_stopped_all L base,
      off_short_release_actual_gradient_bound,off_short_release_deep_guard_live_lower,
      off_short_release_actual_harmonic_grid,eventually_ge_atTop (12:ℕ)] with N hMom hGrad hLive hGrid hN
    intro i hi dial hDial
    let d := offNativeNestedLeftDepth L N i
    have hReady : ∃ D,offNativeNestedLeftDepthReady L N i D := hMom i hi.le
    have hd : Classical.choose hReady+offShortReleaseCutoff L N+1≤d := by
      unfold d offNativeNestedLeftDepth
      rw [dif_pos hReady]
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
    let A (G : Graph) (l r : ℕ) := offNativeNestedLeftRoster N d l r l G
    let U (G : Graph) := ∑ r∈range (offShortReleaseCutoff L N+1),∑ l∈range r,
      ∑ z∈A G l r,|degreeGateNativeMarkedCoefficient N d G 1 dial z|
    refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
      (offShortReleaseGood N) _ (fun G=>(2*C N i/M N i)*U G) 0 i (physicalCompleteGraph N) ?_).trans ?_
    · intro G hg
      have hG : offShortReleaseGood N i G := by simpa using hg
      change _ ≤ (2*C N i/M N i)*U G
      unfold F offNativeNestedLeftActualScore U
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _=>?_ )
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _=>?_ )
      have he : ∀ z∈A G l r,z.1∈G.toFinset := by
        intro z hz
        obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hz).1
        obtain ⟨_,_,hObj⟩ := Finset.mem_image.mp hx
        rw [←congrArg Prod.fst hObj]
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp he).2
      have hRow := off_short_native_signed_row_gradient N d G (A G l r) G.toFinset
        (offShortReleaseActualGradient N base G) dial (C N i) (M N i)
        hc hm (hLive i G hG.1) he (fun e _=>hGrad i G hG.1 base e)
      refine hRow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc
        _ ≤ ∑ e∈G.toFinset,∑ z∈(A G l r).filter (fun z=>z.1=e),
          |degreeGateNativeMarkedCoefficient N d G 1 dial z| :=
          Finset.sum_le_sum fun _ _=>Finset.abs_sum_le_sum_abs _ _
        _ = _ := Finset.sum_fiberwise_of_maps_to he _
    · rw [guardedHostMean_mul]
      exact mul_le_mul_of_nonneg_left hWidth (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
