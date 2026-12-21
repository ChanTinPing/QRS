module

public import TrueFourCycleIndependentOffShortTrueRootForkStoppedMoment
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

private def offShortRootForkDepthReady (L N i a b D : ℕ) : Prop :=
  ∀ d≥D+(a+b)+1,∀ (base : Offer) (dial : ℝ),dial∈Icc (0:ℝ) 1 →
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ z∈offShortTrueRootForkRoster N d L a b G base,
        |degreeGateNativeMarkedCoefficient N d G 1 dial z|)
      i 0 (physicalCompleteGraph N)≤offShortTrueRootForkCoeffScale a b*offShortOldStoppedWidth L a b N i

def offShortTrueRootForkDepth (L N i : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (L+1)×Fin (L+1))).sup fun ab=>
    if h : ∃ D,offShortRootForkDepthReady L N i ab.1.val ab.2.val D then Classical.choose h else 0)+2*L+1

def offShortTrueRootForkScore (L : ℕ) (base : Offer) (a b : ℕ)
    (N i : ℕ) (G : Graph) (dial : ℝ) : ℝ :=
  let d := offShortTrueRootForkDepth L N i
  offNativeRetainedDialScore N d G (offShortTrueRootForkRoster N d L a b G base)
    (offShortReleaseActualGradient N base G) dial

/-- A finite short injective fork at the true physical root, with no
common positive birth, is negligible on the original accepted-prefix
law. No additional probability, wheel, or geometry premise. -/
theorem off_short_true_root_fork_actual_absolute_tail
    (L : ℕ) (base : Offer) (a b : Fin (L+1))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      (ε*(N:ℝ)^(3/2:ℝ) <
        |∑ i∈range (lowerCommonSteps N),∫ dial in (0:ℝ)..1,
          (1-dial)*offShortTrueRootForkScore L base a.val b.val N i
            (offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z) dial|))) atTop (𝓝 0) := by
  let C := offShortReleaseGradientBound
  let M := offShortReleaseLiveFloor
  let W := offShortOldStoppedWidth L a.val b.val
  let K := offShortTrueRootForkCoeffScale a.val b.val
  let F := offShortTrueRootForkScore L base a.val b.val
  have hK : 0≤K := by unfold K offShortTrueRootForkCoeffScale; positivity
  have hSum : Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),
      (2*C N i/M N i)*(K*W N i))/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
    have h := (off_short_old_actual_harmonic L a.val b.val).const_mul K
    rw [mul_zero] at h
    convert h using 1
    funext N
    rw [←mul_div_assoc,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  refine off_short_old_accepted_integrated_absolute_tail offShortReleaseGood F
    (fun N i=>(2*C N i/M N i)*(K*W N i)) ?_ ?_ hSum off_short_release_actual_guard_failure ε hε
  · intro N i G
    let d := offShortTrueRootForkDepth L N i
    let A := offShortTrueRootForkRoster N d L a.val b.val G base
    change Continuous (fun dial => offNativeRetainedDialScore N d G A (offShortReleaseActualGradient N base G) dial)
    simpa only [offNativeRetainedDialScore,mul_div_assoc] using
      ((continuous_const : Continuous (fun _ : ℝ => (2:ℝ))).mul
        (off_native_retained_signed_dial_continuous N d G A
          (offShortReleaseActualGradient N base G) 1))
  · filter_upwards [off_short_true_root_fork_actual_stopped_moment L a.val b.val,
      off_short_release_actual_gradient_bound,off_short_release_deep_guard_live_lower,
      off_short_release_actual_harmonic_grid,eventually_ge_atTop (12:ℕ)] with N hMom hGrad hLive hGrid hN
    intro i hi dial hDial
    let d := offShortTrueRootForkDepth L N i
    have hReady : ∃ D,offShortRootForkDepthReady L N i a.val b.val D := hMom i hi.le
    have hd : Classical.choose hReady+(a.val+b.val)+1≤d := by
      unfold d offShortTrueRootForkDepth
      apply Nat.add_le_add_right
      have hAB : a.val+b.val≤2*L := by have := a.isLt; have := b.isLt; omega
      have hs := Finset.le_sup (f:=fun (ab : Fin (L+1)×Fin (L+1))=>
        if h : ∃ D,offShortRootForkDepthReady L N i ab.1.val ab.2.val D then Classical.choose h else 0)
        (Finset.mem_univ (a,b))
      dsimp only at hs
      rw [dif_pos hReady] at hs
      exact Nat.add_le_add hs hAB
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
    let A (G : Graph) := offShortTrueRootForkRoster N d L a.val b.val G base
    let U (G : Graph) := ∑ z∈A G,|degreeGateNativeMarkedCoefficient N d G 1 dial z|
    refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
      (offShortReleaseGood N) _ (fun G=>(2*C N i/M N i)*U G) 0 i (physicalCompleteGraph N) ?_).trans ?_
    · intro G hg
      have hG : offShortReleaseGood N i G := by simpa using hg
      have he : ∀ z∈A G,z.1∈G.toFinset := fun z hz=>
        (off_short_true_root_fork_roster_literal N d L a.val b.val G base z hz).1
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
      exact mul_le_mul_of_nonneg_left hWidth (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
