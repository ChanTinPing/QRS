module

public import TrueFourCycleIndependentOffNativeActualFixedMarkedShapeMoment
public import TrueFourCycleIndependentOffShortSoleAliasActualOldCellAbsoluteTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Interval
noncomputable section

def offNativeActualNestedFixedRoster (N d l r k : ℕ) (G : Graph) : Finset DegreeGateHostMarkedObject :=
  (degreeGateNativeMarkedSector N d l r k G).filter
    (fun z=>¬offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2)

private def offNativeActualFixedDepthReady (L N i l r k D : ℕ) : Prop :=
  ∀ d≥D+l+r+1,∀ (_base : Offer) (dial : ℝ),dial∈Icc (0:ℝ) 1 →
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ z∈degreeGateNativeMarkedSector N d l r k G,
        |degreeGateNativeMarkedCoefficient N d G 1 dial z|)
      i 0 (physicalCompleteGraph N)≤offNativeFixedShapeMassScale l r k*offShortOldStoppedWidth L l (r-k) N i

def offNativeActualNestedFixedDepth (L N i l r k : ℕ) : ℕ :=
  (if h : ∃ D,offNativeActualFixedDepthReady L N i l r k D then Classical.choose h else 0)+l+r+1

def offNativeActualNestedFixedScore (L l r k : ℕ) (base : Offer)
    (N i : ℕ) (G : Graph) (dial : ℝ) : ℝ :=
  let d := offNativeActualNestedFixedDepth L N i l r k
  offNativeRetainedDialScore N d G (offNativeActualNestedFixedRoster N d l r k G)
    (offShortReleaseActualGradient N base G) dial

/-- A literal nested marked cell with fixed total path lengths is
negligible on the true accepted prefix. This says nothing yet about
the logarithmically growing nested length roster. -/
theorem off_native_actual_nested_fixed_absolute_tail
    (L l r k : ℕ) (hk : k≤l) (base : Offer)
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      (ε*(N:ℝ)^(3/2:ℝ) <
        |∑ i∈range (lowerCommonSteps N),∫ dial in (0:ℝ)..1,
          (1-dial)*offNativeActualNestedFixedScore L l r k base N i
            (offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z) dial|))) atTop (𝓝 0) := by
  let C := offShortReleaseGradientBound
  let M := offShortReleaseLiveFloor
  let W := offShortOldStoppedWidth L l (r-k)
  let K := offNativeFixedShapeMassScale l r k
  let F := offNativeActualNestedFixedScore L l r k base
  have hK : 0≤K := by unfold K offNativeFixedShapeMassScale offNativeFixedMarkedShapeConstant; positivity
  have hSum : Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),
      (2*C N i/M N i)*(K*W N i))/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
    have h := (off_short_old_actual_harmonic L l (r-k)).const_mul K
    rw [mul_zero] at h
    convert h using 1
    funext N
    rw [←mul_div_assoc,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  refine off_short_old_accepted_integrated_absolute_tail offShortReleaseGood F
    (fun N i=>(2*C N i/M N i)*(K*W N i)) ?_ ?_ hSum off_short_release_actual_guard_failure ε hε
  · intro N i G
    let d := offNativeActualNestedFixedDepth L N i l r k
    let A := offNativeActualNestedFixedRoster N d l r k G
    change Continuous (fun dial => offNativeRetainedDialScore N d G A (offShortReleaseActualGradient N base G) dial)
    simpa only [offNativeRetainedDialScore,mul_div_assoc] using
      ((continuous_const : Continuous (fun _ : ℝ => (2:ℝ))).mul
        (off_native_retained_signed_dial_continuous N d G A
          (offShortReleaseActualGradient N base G) 1))
  · filter_upwards [off_native_actual_fixed_marked_shape_moment L l r k hk,
      off_short_release_actual_gradient_bound,off_short_release_deep_guard_live_lower,
      off_short_release_actual_harmonic_grid,eventually_ge_atTop (12:ℕ)] with N hMom hGrad hLive hGrid hN
    intro i hi dial hDial
    let d := offNativeActualNestedFixedDepth L N i l r k
    have hReady : ∃ D,offNativeActualFixedDepthReady L N i l r k D := hMom i hi.le
    have hd : Classical.choose hReady+l+r+1≤d := by
      unfold d offNativeActualNestedFixedDepth
      rw [dif_pos hReady]
    have hWidth := Classical.choose_spec hReady d hd base dial hDial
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
    let A (G : Graph) := offNativeActualNestedFixedRoster N d l r k G
    let U (G : Graph) := ∑ z∈A G,|degreeGateNativeMarkedCoefficient N d G 1 dial z|
    refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
      (offShortReleaseGood N) _ (fun G=>(2*C N i/M N i)*U G) 0 i (physicalCompleteGraph N) ?_).trans ?_
    · intro G hg
      have hG : offShortReleaseGood N i G := by simpa using hg
      have he : ∀ z∈A G,z.1∈G.toFinset := by
        intro z hz
        obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hz).1
        obtain ⟨_,_,hObj⟩ := Finset.mem_image.mp hx
        rw [←congrArg Prod.fst hObj]
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp he).2
      have hRow := off_short_native_signed_row_gradient N d G (A G) G.toFinset
        (offShortReleaseActualGradient N base G) dial (C N i) (M N i)
        hc hm (hLive i G hG.1) he (fun e _=>hGrad i G hG.1 base e)
      refine hRow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc
        _ ≤ ∑ e∈G.toFinset,∑ z∈(A G).filter (fun z=>z.1=e),
          |degreeGateNativeMarkedCoefficient N d G 1 dial z| :=
          Finset.sum_le_sum fun _ _=>Finset.abs_sum_le_sum_abs _ _
        _ = _ := Finset.sum_fiberwise_of_maps_to he _
    · rw [guardedHostMean_mul]
      refine mul_le_mul_of_nonneg_left ((off_fresh_short_guarded_host_mono_at_terminal
        (physicalCompleteOffers N) (offShortReleaseGood N) _ _ 0 i (physicalCompleteGraph N)
        (fun G _=>?_)).trans hWidth) (by positivity)
      unfold U A offNativeActualNestedFixedRoster
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun z _ _=>abs_nonneg _)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
