module

public import TrueFourCycleIndependentOffShortActualReleaseFixedSum
public import BookSingleSurvivalGlobalRankLaw
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Classical Filter Finset JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.RankPermutation
open JSP960.CodegreeMomentAssembly JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Topology BigOperators
noncomputable section

def offShortReleaseCutA : ℝ := canonicalBFLGamma/4

def offShortReleaseGood (N i : ℕ) (G : Graph) : Prop :=
  offDeepWheelGood N i G ∧ t4ActualGood N offShortReleaseCutA i G ∧
    G.Sublist (physicalCompleteGraph N)

private theorem offShortReleaseTrace_sublist
    (N : ℕ) {H : ℕ} (i : ℕ) (G : Graph) (w : PrefixTrace H)
    (hs : G.Sublist (physicalCompleteGraph N)) :
    traceGood (offDeepWheelGood N) i G w →
    traceGood (t4ActualGood N offShortReleaseCutA) i G w →
    traceGood (offShortReleaseGood N) i G w := by
  induction H generalizing i G with
  | zero => intro hD hT; exact ⟨hD,hT,hs⟩
  | succ H ih =>
    intro hD hT
    change _ ∧ w.1.isSome ∧ _ at hD hT ⊢
    have hAdvance : (advance G w.1).Sublist G := by
      cases h : w.1 with
      | none => simp [JSP960.BookSingleSurvival.PrefixMixture.advance,h]
      | some τ =>
        simp only [JSP960.BookSingleSurvival.PrefixMixture.advance,h,removeOffer]
        letI : BEq Edge := instBEqEdge_removalProcess
        exact (List.erase_sublist (α:=Edge)).trans
          ((List.erase_sublist (α:=Edge)).trans (List.erase_sublist (α:=Edge)))
    exact ⟨⟨hD.1,hT.1,hs⟩,hD.2.1,ih _ _ w.2 (hAdvance.trans hs) hD.2.2 hT.2.2⟩

/-- One actual accepted-prefix bad probability for the common guard.
The sublist restriction costs nothing and the two wheel orders
contribute their own (not assumed nested) good events. -/
theorem off_short_release_actual_guard_failure :
    Tendsto (fun N=>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood (offShortReleaseGood N) 0 (physicalCompleteGraph N) w)))
      atTop (𝓝 0) := by
  have ha : 0<offShortReleaseCutA := by norm_num [offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have hA : offShortReleaseCutA<canonicalBFLGamma := by
    norm_num [offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have hT4 := t4_eventually_cut_gate ha hA 1 (by norm_num)
  have hDeep := off_deep_signed_gate_prefix_tail 1 (by norm_num)
  have hn := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).const_mul 7
  simp only [mul_zero] at hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hn ?_ ?_
  · apply Eventually.of_forall
    intro N
    unfold prob
    exact Finset.sum_nonneg (fun w hw=>mul_nonneg ((independentOffPrefixLaw N).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num))
  · filter_upwards [hT4,hDeep] with N h4 hd
    let T := physicalCompleteOffers N
    let H := lowerCommonSteps N
    let G := physicalCompleteGraph N
    let D := prefixLaw T H G
    have hd' : prob D (fun w=>decide (¬traceGood (offDeepWheelGood N) 0 G w))≤2*(N:ℝ)^(-1:ℝ) := by
      have hCut : sharedCutEta = offDeepEta := by norm_num [offDeepEta,sharedCutEta]
      rw [← hCut] at hd
      exact hd
    have h4' : prob D (fun w=>decide (¬traceGood (t4ActualGood N offShortReleaseCutA) 0 G w))≤
        5*(N:ℝ)^(-1:ℝ) := by
      let g := t4ActualGood N offShortReleaseCutA
      have hEq : prob D (fun w=>decide (¬traceGood g 0 G w)) =
          prob (actualRankLaw T) (fun r=>!actualRankGate T H G g r) := by
        rw [←rank_accepted_prefix_probability T H G (completeInitial_nodup N)]
        apply congrArg (prob (actualRankLaw T))
        funext r
        simp [actualRankGate]
      rw [hEq]
      exact h4
    change prob D _≤_
    have hUnion : prob D (fun w=>decide (¬traceGood (offShortReleaseGood N) 0 G w))≤
        prob D (fun w=>decide (¬traceGood (offDeepWheelGood N) 0 G w))+
        prob D (fun w=>decide (¬traceGood (t4ActualGood N offShortReleaseCutA) 0 G w)) := by
      unfold prob
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro w hw
      rw [←mul_add]
      apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg w hw)
      by_cases hD : traceGood (offDeepWheelGood N) 0 G w <;>
        by_cases hT : traceGood (t4ActualGood N offShortReleaseCutA) 0 G w
      · have hg := offShortReleaseTrace_sublist N 0 G w (List.Sublist.refl G) hD hT
        simp [bit,hg,hD,hT]
      · by_cases hg : traceGood (offShortReleaseGood N) 0 G w <;> norm_num [bit,hg,hD,hT]
      · by_cases hg : traceGood (offShortReleaseGood N) 0 G w <;> norm_num [bit,hg,hD,hT]
      · by_cases hg : traceGood (offShortReleaseGood N) 0 G w <;> norm_num [bit,hg,hD,hT]
    change prob D _ ≤ 7*(N:ℝ)^(-1:ℝ)
    exact hUnion.trans (by linarith only [hd',h4'])

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
