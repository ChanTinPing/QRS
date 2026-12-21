module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshHarmonic
public import TrueFourCycleIndependentOffShortSoleAliasActualOldCellAbsoluteTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

def offShortFreshActualRoster (N d L B a b : ℕ) (G : Graph) (base : Offer) (shared : Bool) :=
  (offShortFreshKeptDepths (offShortReleaseCutoff L N) B a b).biUnion
    (fun k=>offShortActualFreshSelected N d k a b L B G base shared)

theorem off_short_fresh_actual_selected_keys (N d k L B a b : ℕ) (G : Graph)
    (base : Offer) (shared : Bool) (z : DegreeGateHostMarkedObject)
    (hz : z∈offShortActualFreshSelected N d k a b L B G base shared) :
    z.1∈G.toFinset ∧ z.2.1.1.length=k+1+a := by
  obtain ⟨w,_,hW⟩ := Finset.mem_map.mp hz
  change w.val=z at hW
  subst z
  obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp w.property
  obtain ⟨⟨m,n⟩,hM,hObj⟩ := Finset.mem_image.mp hX
  refine ⟨?_,?_⟩
  · rw [←congrArg Prod.fst hObj]
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp he).2
  · rw [←congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hObj]
    exact (Finset.mem_filter.mp hM).2.2.2.1

theorem off_short_fresh_actual_roster_root (N d L B a b : ℕ) (G : Graph)
    (base : Offer) (shared : Bool) (e : CutEdge G) (dial : ℝ) :
    ∑ z∈(offShortFreshActualRoster N d L B a b G base shared).filter (fun z=>z.1=e.val),
      degreeGateNativeMarkedCoefficient N d G 1 dial z =
      offShortFreshActualRootRow N d L B a b G base shared e dial := by
  unfold offShortFreshActualRoster offShortFreshActualRootRow
  have hFilter :
      ((offShortFreshKeptDepths (offShortReleaseCutoff L N) B a b).biUnion
        (fun k=>offShortActualFreshSelected N d k a b L B G base shared)).filter (fun z=>z.1=e.val) =
      (offShortFreshKeptDepths (offShortReleaseCutoff L N) B a b).biUnion
        (fun k=>offShortFreshActualRootSelected N d k a b L B G base shared e) := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_biUnion,offShortFreshActualRootSelected]
    constructor
    · rintro ⟨⟨k,hk,hz⟩,he⟩
      exact ⟨k,hk,hz,he⟩
    · rintro ⟨k,hk,hz,he⟩
      exact ⟨⟨k,hk,hz⟩,he⟩
  rw [hFilter,Finset.sum_biUnion]
  intro k _ k' _ hne
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  have hk := (off_short_fresh_actual_selected_keys N d k L B a b G base shared z (mem_filter.mp hz).1).2
  have hk' := (off_short_fresh_actual_selected_keys N d k' L B a b G base shared z (mem_filter.mp hz').1).2
  exact hne (by omega)

private def offShortFreshDepthReady (L B N i a b D : ℕ) : Prop :=
  ∀ d≥D+offShortReleaseCutoff L N+1,∀ (base : Offer) (shared : Bool) (dial : ℝ),
    dial∈Icc (0:ℝ) 1 →
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ e : CutEdge G,|offShortFreshActualRootRow N d L B a b G base shared e dial|)
      i 0 (physicalCompleteGraph N)≤offShortFreshStoppedWidth L B a b N i

def offShortFreshActualDepth (L B N i : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (L+1)×Fin (L+1))).sup fun ab=>
    if h : ∃ D,offShortFreshDepthReady L B N i ab.1.val ab.2.val D then Classical.choose h else 0) +
      offShortReleaseCutoff L N+1

def offShortFreshActualCellScore (L B : ℕ) (base : Offer) (a b : ℕ) (shared : Bool)
    (N i : ℕ) (G : Graph) (dial : ℝ) : ℝ :=
  let d := offShortFreshActualDepth L B N i
  offNativeRetainedDialScore N d G (offShortFreshActualRoster N d L B a b G base shared)
    (offShortReleaseActualGradient N base G) dial

set_option maxHeartbeats 550000 in
/-- Absolute tail for the literal oriented ordinary fresh short
cell. There are no external probability, host, or geometry inputs. -/
theorem off_short_fresh_actual_cell_absolute_tail
    (L B : ℕ) (base : Offer) (a b : Fin (L+1)) (shared : Bool)
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      (ε*(N:ℝ)^(3/2:ℝ) <
        |∑ i∈range (lowerCommonSteps N),∫ dial in (0:ℝ)..1,
          (1-dial)*offShortFreshActualCellScore L B base a.val b.val shared N i
            (offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z) dial|))) atTop (𝓝 0) := by
  let C := offShortReleaseGradientBound
  let M := offShortReleaseLiveFloor
  let W := offShortFreshStoppedWidth L B a.val b.val
  let F := offShortFreshActualCellScore L B base a.val b.val shared
  have ha : a.val≤L := by have := a.isLt; omega
  have hb : b.val≤L := by have := b.isLt; omega
  have hv := off_short_release_exponents.1
  have hv5 : 5*offShortReleaseV<offDeepGamma := by
    norm_num [offShortReleaseV,offDeepEta,offDeepGamma,offDeepM]
  have hA : 0<offDeepA := by norm_num [offDeepA]
  have hOld := ((tendsto_rpow_neg_atTop (show 0<offDeepA/2 by linarith)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop)).const_mul 2
  rw [mul_zero] at hOld
  refine off_short_old_accepted_integrated_absolute_tail offShortReleaseGood F
    (fun N i=>(2*C N i/M N i)*W N i) ?_ ?_
    (off_short_fresh_actual_harmonic L B a.val b.val ha hb)
    off_short_release_actual_guard_failure ε hε
  · intro N i G
    let d := offShortFreshActualDepth L B N i
    let A := offShortFreshActualRoster N d L B a.val b.val G base shared
    change Continuous (fun dial =>
      offNativeRetainedDialScore N d G A (offShortReleaseActualGradient N base G) dial)
    simpa only [offNativeRetainedDialScore,mul_div_assoc] using
      ((continuous_const : Continuous (fun _ : ℝ => (2:ℝ))).mul
        (off_native_retained_signed_dial_continuous N d G A (offShortReleaseActualGradient N base G) 1))
  · filter_upwards [off_short_fresh_actual_root_row_stopped L B a.val b.val ha hb,
      off_short_release_actual_gradient_bound,off_short_release_deep_guard_live_lower,
      off_short_release_actual_harmonic_grid,off_fresh_short_deep_gradient_parameters hv hv5,
      hOld.eventually_le_const (show (0:ℝ)<1 by norm_num),eventually_ge_atTop (12:ℕ)]
      with N hMom hGrad hLive hGrid hNum hOldN hN
    intro i hi dial hdial
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let S := degreeGateNormHorizon h
    let ζ := offShortReleaseStripe N i
    let X := (N:ℝ)^offShortReleaseV
    have hi' : i≤actualCut offDeepEta N := by
      have hiCut := hi.le
      norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hiCut ⊢
      exact hiCut
    have hEq : sharedBFLD N i=h := by
      change sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i
      rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
      rfl
    obtain ⟨hX,hSX,hh,hInv,_,_,hNum'⟩ := hNum i hi'
    rw [hEq] at hSX hh hInv
    have hp : 0<h := by linarith
    have hζ : 0≤ζ := (div_nonneg (by norm_num) hp.le).trans hInv
    have hSmall : ζ*S≤1 := by
      have hX4 : X≤X^5 := by
        simpa only [pow_one] using pow_le_pow_right₀ hX (show 1≤5 by decide)
      change 3200 * X^2 * (1000 * X^3 * ζ) ≤ _ at hNum'
      change S ≤ X at hSX
      nlinarith only [mul_nonneg (pow_nonneg (show 0 ≤ X by linarith only [hX]) 5) hζ,hNum',mul_le_mul_of_nonneg_right hX4 hζ,mul_le_mul_of_nonneg_left hSX hζ]
    have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hn0 : 0<(N:ℝ) := by linarith
    have hδ : (N:ℝ)^(-offDeepA)≤1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : -offDeepA≤0)
    have hδS : 2*(N:ℝ)^(-offDeepA)*S≤1 := by
      have hvA : offShortReleaseV≤offDeepA/2 := by norm_num [offShortReleaseV,offDeepEta,offDeepA]
      calc
        _ ≤ 2*(N:ℝ)^(-offDeepA)*X := mul_le_mul_of_nonneg_left hSX (by positivity)
        _ ≤ 2*(N:ℝ)^(-offDeepA/2) := by
          unfold X; rw [mul_assoc,←Real.rpow_add hn0]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by norm_num)
        _ ≤ _ := by rw [neg_div]; exact hOldN
    have hReady : ∃ D,offShortFreshDepthReady L B N i a.val b.val D := by
      obtain ⟨D,hD⟩ := hMom i hi.le
      exact ⟨D,fun d hd base shared dial hdial=>hD d hd base shared dial hdial hh hζ hSmall hδ hδS⟩
    let d := offShortFreshActualDepth L B N i
    have hd : Classical.choose hReady+offShortReleaseCutoff L N+1≤d := by
      unfold d offShortFreshActualDepth
      apply Nat.add_le_add_right
      apply Nat.add_le_add_right
      have hs := Finset.le_sup (f:=fun (ab : Fin (L+1)×Fin (L+1))=>
        if h : ∃ D,offShortFreshDepthReady L B N i ab.1.val ab.2.val D then Classical.choose h else 0)
        (Finset.mem_univ (a,b))
      simpa only [dif_pos hReady] using hs
    have hWidth := Classical.choose_spec hReady d hd base shared dial hdial
    have hc : 0≤C N i := by unfold C offShortReleaseGradientBound bflSignedWeight; positivity
    have hm : 0<M N i := by
      have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi.le
      have hm' : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hGrid.1,hiR]
      change 0<(lowerCommonM₀ N-3*(i:ℝ))*h/6
      positivity
    let U (G : Graph) := ∑ e : CutEdge G,|offShortFreshActualRootRow N d L B a.val b.val G base shared e dial|
    refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
      (offShortReleaseGood N) _ (fun G=>(2*C N i/M N i)*U G) 0 i (physicalCompleteGraph N) ?_).trans ?_
    · intro G hg
      have hg' : offShortReleaseGood N i G := by simpa using hg
      let A := offShortFreshActualRoster N d L B a.val b.val G base shared
      have hMem : ∀ z∈A,z.1∈G.toFinset := by
        intro z hz
        obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hz
        exact (off_short_fresh_actual_selected_keys N d k L B a.val b.val G base shared z hk).1
      have h := off_short_native_signed_row_gradient N d G A G.toFinset
        (offShortReleaseActualGradient N base G) dial (C N i) (M N i)
        hc hm (hLive i G hg'.1) hMem (fun e _=>hGrad i G hg'.1 base e)
      refine h.trans_eq ?_
      unfold U
      congr 1
      rw [←Finset.sum_attach]
      exact Finset.sum_congr rfl (fun e _=>congrArg abs
        (off_short_fresh_actual_roster_root N d L B a.val b.val G base shared e dial))
    · rw [guardedHostMean_mul]
      exact mul_le_mul_of_nonneg_left hWidth (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
