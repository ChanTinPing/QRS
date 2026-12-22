module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldAbsoluteTailAssembler
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalDegreeAdaptive
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

def offShortOldDepthReady (L B N i a b D : ℕ) (base : Offer) : Prop :=
  ∀ d≥D+offShortReleaseCutoff L N+1,∀ shared : Bool,∀ dial∈Icc (0:ℝ) 1,
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ k∈range (offShortReleaseCutoff L N),
        ∑ z∈offShortActualOldSelected N d k a b L B G base shared,
          |degreeGateNativeMarkedCoefficient N d G 1 dial z|)
      i 0 (physicalCompleteGraph N)≤offShortOldStoppedWidth L a b N i

/-- Common finite scanner depth for all oriented short cells at
the given actual grid point. It is selected before the host, dial,
root or any marked object. -/
def offShortOldActualDepth (L B : ℕ) (base : Offer) (N i : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (L+1)×Fin (L+1))).sup fun ab=>
     if h : ∃ D,offShortOldDepthReady L B N i ab.1.val ab.2.val D base then Classical.choose h else 0)
  +offShortReleaseCutoff L N+1

def offShortOldActualCellScore (L B : ℕ) (base : Offer) (a b : ℕ) (shared : Bool)
    (N i : ℕ) (G : Graph) (dial : ℝ) : ℝ :=
  let d := offShortOldActualDepth L B base N i
  ∑ k∈range (offShortReleaseCutoff L N),
    offNativeRetainedDialScore N d G (offShortActualOldSelected N d k a b L B G base shared)
      (offShortReleaseActualGradient N base G) dial

/-- Original oriented old-tip cell absolute tail, with the actual
accepted prefix and no probabilistic, geometric or symbolic-width
hypothesis. All cells share the actual scanner depth. -/
theorem off_short_old_actual_cell_absolute_tail
    (L B : ℕ) (base : Offer) (a b : Fin (L+1)) (shared : Bool)
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      (ε*(N:ℝ)^(3/2:ℝ) <
        |∑ i∈range (lowerCommonSteps N),∫ dial in (0:ℝ)..1,
          (1-dial)*offShortOldActualCellScore L B base a.val b.val shared N i
            (offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z) dial|))) atTop (𝓝 0) := by
  let F := offShortOldActualCellScore L B base a.val b.val shared
  let C := offShortReleaseGradientBound
  let M := offShortReleaseLiveFloor
  let W := offShortOldStoppedWidth L a.val b.val
  refine off_short_old_accepted_integrated_absolute_tail offShortReleaseGood F
    (fun N i=>(2*C N i/M N i)*W N i) ?_ ?_ (off_short_old_actual_harmonic L a.val b.val)
    off_short_release_actual_guard_failure ε hε
  · intro N i G
    apply continuous_finsetSum
    intro k _
    let d := offShortOldActualDepth L B base N i
    let A := offShortActualOldSelected N d k a.val b.val L B G base shared
    change Continuous (fun dial =>
      offNativeRetainedDialScore N d G A (offShortReleaseActualGradient N base G) dial)
    simp only [offNativeRetainedDialScore,mul_div_assoc]
    exact (continuous_const : Continuous (fun _ : ℝ => (2:ℝ))).mul
      (off_native_retained_signed_dial_continuous N d G A (offShortReleaseActualGradient N base G) 1)
  · filter_upwards [off_short_old_actual_selected_stopped_moment L B a.val b.val base,
      off_short_release_actual_gradient_bound,off_short_release_deep_guard_live_lower,
      off_short_release_actual_harmonic_grid,eventually_ge_atTop (12:ℕ)] with N hMom hGrad hLive hGrid hN
    intro i hi dial hdial
    let D0 (ab : Fin (L+1)×Fin (L+1)) :=
      if h : ∃ D,offShortOldDepthReady L B N i ab.1.val ab.2.val D base then Classical.choose h else 0
    let d := offShortOldActualDepth L B base N i
    have hReady : ∃ D,offShortOldDepthReady L B N i a.val b.val D base := hMom i hi.le
    have hD0 : offShortOldDepthReady L B N i a.val b.val (D0 (a,b)) base := by
      unfold D0; rw [dite_eq_left hReady]; exact Classical.choose_spec hReady
    have hDh : D0 (a,b)+offShortReleaseCutoff L N+1≤d := by
      change D0 (a,b)+offShortReleaseCutoff L N+1≤Finset.univ.sup D0+offShortReleaseCutoff L N+1
      exact Nat.add_le_add_right (Nat.add_le_add_right
        (Finset.le_sup (f := D0) (Finset.mem_univ (a,b))) _) _
    have hhWidth := hD0 d hDh shared dial hdial
    have hc : 0≤C N i := by unfold C offShortReleaseGradientBound bflSignedWeight; positivity
    have hm : 0<M N i := by
      let m := lowerCommonM₀ N-3*(i:ℝ)
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi.le
      have hm : 0 < m := by unfold m; linarith only [hGrid.1,hiR]
      have hi' : i≤actualCut offDeepEta N := by
        have hi0 := hi.le
        norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hi0 ⊢
        exact hi0
      have hh := (wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
        (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi').2.2.1
      have hN₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
      change 0 < m*h/6
      exact div_pos (mul_pos hm ((Real.rpow_pos_of_pos hN₀ _).trans_le hh)) (by norm_num)
    let U (G : Graph) := ∑ k∈range (offShortReleaseCutoff L N),
        ∑ z∈offShortActualOldSelected N d k a.val b.val L B G base shared,
          |degreeGateNativeMarkedCoefficient N d G 1 dial z|
    refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
      (offShortReleaseGood N) _ (fun G=>(2*C N i/M N i)*U G) 0 i (physicalCompleteGraph N)
      (fun G hg=>?_)).trans ?_
    · have hg' : offShortReleaseGood N i G := by simpa using hg
      let T := liveProposals (physicalCompleteOffers N) G
      have hTC : M N i≤(T.card:ℝ) := hLive i G hg'.1
      change |∑ k∈range (offShortReleaseCutoff L N),
        offNativeRetainedDialScore N d G (offShortActualOldSelected N d k a.val b.val L B G base shared)
          (offShortReleaseActualGradient N base G) dial|≤_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      change _ ≤ (2*C N i/M N i)*U G
      unfold U
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      let A := offShortActualOldSelected N d k a.val b.val L B G base shared
      let f (z : DegreeGateHostMarkedObject) := degreeGateNativeMarkedCoefficient N d G 1 dial z
      have hA : ∀ z∈A,z.1∈G.toFinset := fun z hz=>
        (off_short_old_actual_selected_card_guard N d k a.val b.val L B G base shared z hz).2.2
      have hRow := off_short_native_signed_row_gradient N d G A G.toFinset
        (offShortReleaseActualGradient N base G) dial (C N i) (M N i) hc hm hTC hA
        (fun e _=>hGrad i G hg'.1 base e)
      refine hRow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc
        _ ≤ ∑ e∈G.toFinset,∑ z∈A.filter (fun z=>z.1=e),|f z| :=
          Finset.sum_le_sum (fun _ _=>Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ z∈A,|f z| := Finset.sum_fiberwise_of_maps_to hA _
    · rw [guardedHostMean_mul]
      exact mul_le_mul_of_nonneg_left hhWidth (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
