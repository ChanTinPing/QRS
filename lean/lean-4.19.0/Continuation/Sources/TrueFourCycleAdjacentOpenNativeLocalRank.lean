module

-- Source only. Unconditional actual jointly-open adjacent tail via local boxes and one guard union.
public import TrueFourCycleAdjacentOpenNativeLocalClose
public import TrueFourCycleAdjacentOpenLocalBoxPrefixGuard
public import TrueFourCycleAdjacentOpenExtraGuardPower
public import TrueFourCycleAdjacentTripleGuardActual
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.CodegreeMomentAssembly JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology
noncomputable section

def nativeAdjacentJointLocalKeep (n r₀ r₁ : ℕ) (w : PrefixTrace (lowerCommonSteps n)) : Bool :=
  nativeAdjacentLocalPrefixKeep n r₀ nativeC4CutA w &&
    (decide (traceGood (effectiveActualMixedSharedGuard n r₁ nativeGradientA) 0
      (physicalCompleteGraph n) w) &&
      !decide (∃ j : Fin 3↪Fin n,20≤(tripleNeighbourFinset (host (physicalCompleteGraph n) w) j).card))

private theorem native_adjacent_joint_keep_split (n r₀ r₁ : ℕ)
    (w : PrefixTrace (lowerCommonSteps n))
    (h : nativeAdjacentJointLocalKeep n r₀ r₁ w=true) :
    let g := host (physicalCompleteGraph n) w
    nativeAdjacentLocalPrefixKeep n r₀ nativeC4CutA w=true ∧
    degreeGateStrongPrefix n r₁ nativeGradientA (lowerCommonSteps n) g ∧
    ∀ j : Fin 3↪Fin n,(tripleNeighbourFinset g j).card≤20 := by
  intro g
  unfold nativeAdjacentJointLocalKeep at h
  simp only [Bool.and_eq_true,decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨h₀,h₁,h₂⟩ := h
  have h₂' : ¬∃ j : Fin 3↪Fin n,20≤(tripleNeighbourFinset g j).card := by
    intro hBad
    have hb : decide (∃ j : Fin 3↪Fin n,20≤(tripleNeighbourFinset g j).card)=true := decide_eq_true hBad
    exact (by decide : true ≠ false) (hb.symm.trans h₂)
  refine ⟨h₀,?_,fun j=>le_of_lt (lt_of_not_ge (fun hBad=>h₂' ⟨j,hBad⟩))⟩
  unfold effectiveActualMixedSharedGuard at h₁
  rw [traceGood_pair_guard] at h₁
  simpa only [zero_add] using native_c4_trace_endpoint
    (degreeGateStrongPrefix n r₁ nativeGradientA) w h₁.2

set_option maxHeartbeats 6000000 in
theorem exists_native_adjacent_joint_local_keep :
    ∃ r₀ r₁, Tendsto (fun n : ℕ=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=> !nativeAdjacentJointLocalKeep n r₀ r₁ w)) atTop (𝓝 0) := by
  let c := canonicalBFLGamma/100
  have hc : 0<c := by unfold c; norm_num [canonicalBFLGamma,canonicalBFLM]
  have ha := native_c4_cut_a_pos
  have ha₀ : nativeC4CutA<canonicalBFLGamma := by
    norm_num [nativeC4CutA,canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  have ha₁ : 0<nativeGradientA := by norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  have ha₁' : nativeGradientA<canonicalBFLGamma := by norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  have haC : 6*c≤nativeC4CutA := by
    unfold c
    norm_num [nativeC4CutA,canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  have haC' : 6*c≤nativeGradientA := by
    unfold c
    norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  have hW : 6*c≤2*sharedCutEta := by
    unfold c
    norm_num [canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hHalf : 6*c≤1/2 := by unfold c; norm_num [canonicalBFLGamma,canonicalBFLM]
  obtain ⟨r₀,hA⟩ := eventually_native_adjacent_local_prefix_keep_loss ha ha₀ hc haC hW hHalf 1 (by norm_num)
  obtain ⟨r₁,hB⟩ := effective_mixed_actual_shared_guard_loss ha₁ ha₁' hc haC' hW hHalf 1 (by norm_num)
  refine ⟨r₀,r₁,?_⟩
  have hP (a : ℝ) (ha : 0<a) := (tendsto_rpow_neg_atTop ha).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hRho : Tendsto nativePrefixCenterRadius atTop (𝓝 0) :=
    hP _ (div_pos terminalUniformDegreeExponent_pos (by norm_num))
  have hUpper := (((((hP 1 (by norm_num)).const_mul 8).add
    ((hRho.const_mul 8).add ((hP 2 (by norm_num)).const_mul 4))).add
      ((hP (1/8) (by norm_num)).const_mul 2946)).add
      ((hP 1 (by norm_num)).const_mul 8)).add (hP 6 (by norm_num))
  simp only [mul_zero,add_zero] at hUpper
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hUpper
  · unfold prob
    exact sum_nonneg fun w hw=>mul_nonneg ((prefixLaw _ _ _).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num)
  filter_upwards [hA,hB,eventually_native_accepted_triple_codegree_tail] with n hA hB hC
  let g := physicalCompleteGraph n
  let T := physicalCompleteOffers n
  let H := lowerCommonSteps n
  let Q := prefixLaw T H g
  let A (w : PrefixTrace H) := !nativeAdjacentLocalPrefixKeep n r₀ nativeC4CutA w
  let B (w : PrefixTrace H) := !decide (traceGood (effectiveActualMixedSharedGuard n r₁ nativeGradientA) 0 g w)
  let D (w : PrefixTrace H) := decide (traceGood (nativeC4Strong n) 0 g w ∧
    ∃ j : Fin 3↪Fin n,20≤(tripleNeighbourFinset (host g w) j).card)
  have hB' : prob Q B≤8*(n:ℝ)^(-(1:ℝ)) := by
    rw [←rank_accepted_prefix_probability T H g (completeInitial_nodup n) B]
    exact hB
  have hC' : prob Q D≤(n:ℝ)^(-(6:ℝ)) := hC
  have hSub := prob_mono_on Q (fun w=> !nativeAdjacentJointLocalKeep n r₀ r₁ w)
    (fun w=>(A w || B w) || D w) (by
      intro w _ hw
      by_cases hA : nativeAdjacentLocalPrefixKeep n r₀ nativeC4CutA w=true
      · have hStrong := (native_adjacent_local_prefix_keep_components n r₀ nativeC4CutA w hA).1
        by_cases hB : traceGood (effectiveActualMixedSharedGuard n r₁ nativeGradientA) 0 g w
        · by_cases hD : ∃ j : Fin 3↪Fin n,20≤(tripleNeighbourFinset (host g w) j).card
          · have hd : D w=true := decide_eq_true ⟨hStrong,hD⟩
            simp [hd]
          · simp [nativeAdjacentJointLocalKeep,hA,hB,hD,g] at hw
        · simp [A,B,hB]
      · simp [A,Bool.eq_false_of_not_eq_true hA])
  refine hSub.trans ((finite_prob_or_bound Q (fun w=>A w || B w) D).trans ?_)
  refine (add_le_add_right (finite_prob_or_bound Q A B) _).trans ?_
  exact add_le_add (add_le_add hA hB') hC'

/-- Genuine jointly-open adjacent OFF tends to zero at the same
conditional capacity as the separately strict occupied split. -/
theorem native_adjacent_open_local_box_normalized_tail (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (ε≤|prefixAdjacentOpenNormalized n (host (physicalCompleteGraph n) w)|)))
      atTop (𝓝 0) := by
  obtain ⟨r₀,r₁,hKeep⟩ := exists_native_adjacent_joint_local_keep
  obtain ⟨σ,hσ,hBound⟩ := eventually_native_adjacent_open_local_paid_close r₀
  refine native_adjacent_open_tail_of_guarded_power
    (fun n=>nativeAdjacentJointLocalKeep n r₀ r₁) hKeep 61673 σ hσ ?_ ε hε
  filter_upwards [hBound] with n h
  intro w _ hKeep
  obtain ⟨hL,hA,hTriple⟩ := native_adjacent_joint_keep_split n r₀ r₁ w hKeep
  obtain ⟨hGood,hG,hF,hErr⟩ := native_adjacent_local_prefix_keep_components n r₀ nativeC4CutA w hL
  exact h r₁ w hGood hG hA hF hTriple hErr

#print axioms native_adjacent_open_local_box_normalized_tail
end
end JSP960.TrueFourCycle
