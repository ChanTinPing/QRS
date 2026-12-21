module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkJointAcceptedGuard
public import TrueFourCycleSameMOrdinaryThickGuard
@[expose] public section

/-! Charge the guard loss on the same original-rank sample as the ordinary
debit, with a tail power sufficient for the deterministic step cap. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy

open Filter Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalDegreeAdaptive JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.RankPermutation JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

private theorem off_thin_trace_inter {k : ℕ} (P Q : ℕ → Graph → Prop)
    (j : ℕ) (G : Graph) (w : PrefixTrace k)
    (hP : traceGood P j G w) (hQ : traceGood Q j G w) :
    traceGood (fun i g => P i g ∧ Q i g) j G w := by
  induction k generalizing j G with
  | zero => exact ⟨hP, hQ⟩
  | succ k ih => exact ⟨⟨hP.1, hQ.1⟩, hP.2.1, ih _ _ w.2 hP.2.2 hQ.2.2⟩

private theorem off_thin_release_trace
    (N : ℕ) {k : ℕ} (j : ℕ) (G : Graph) (w : PrefixTrace k)
    (hSub : G.Sublist (physicalCompleteGraph N))
    (hDeep : traceGood (offDeepWheelGood N) j G w)
    (hBase : traceGood (t4ActualGood N offShortReleaseCutA) j G w) :
    traceGood (offShortReleaseGood N) j G w := by
  induction k generalizing j G with
  | zero => exact ⟨hDeep,hBase,hSub⟩
  | succ k ih =>
    change _ ∧ w.1.isSome ∧ _ at hDeep hBase ⊢
    have hAdvance : (advance G w.1).Sublist G := by
      cases h : w.1 with
      | none => simp [JSP960.BookSingleSurvival.PrefixMixture.advance,h]
      | some t =>
        simp only [JSP960.BookSingleSurvival.PrefixMixture.advance,h,removeOffer]
        letI : BEq Edge := instBEqEdge_removalProcess
        exact (List.erase_sublist (α:=Edge)).trans
          ((List.erase_sublist (α:=Edge)).trans (List.erase_sublist (α:=Edge)))
    exact ⟨⟨hDeep.1,hBase.1,hSub⟩,hDeep.2.1,
      ih _ _ w.2 (hAdvance.trans hSub) hDeep.2.2 hBase.2.2⟩

/-- The complete short-release trace has polynomially small failure
for any fixed exponent, before shortening to the charged step. -/
theorem off_thin_full_release_rank_tail (q : ℝ) (hq : 0 ≤ q) :
    ∀ᶠ N : ℕ in atTop,
      let T := physicalCompleteOffers N
      let H := lowerCommonSteps N
      let G := physicalCompleteGraph N
      prob (actualRankLaw T)
        (fun z => !actualRankGate T H G (offShortReleaseGood N) z) ≤
          7*(N:ℝ)^(-q) := by
  have ha : 0 < offShortReleaseCutA := by norm_num [offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have haγ : offShortReleaseCutA < canonicalBFLGamma := by
    norm_num [offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  filter_upwards [off_deep_signed_gate_prefix_tail q hq,
    t4_eventually_cut_gate ha haγ q hq] with N hDeep hBase
  intro T H G
  let D := offDeepWheelGood N
  let A := t4ActualGood N offShortReleaseCutA
  let badD := fun w : PrefixTrace H => decide (¬traceGood D 0 G w)
  have hDeepPrefix : prob (prefixLaw T H G) badD ≤ 2*(N:ℝ)^(-q) := by
    have hCut : sharedCutEta = offDeepEta := by norm_num [offDeepEta,sharedCutEta]
    rw [←hCut] at hDeep
    exact hDeep
  have hDeepRank : prob (actualRankLaw T) (fun z => !actualRankGate T H G D z) ≤
      2*(N:ℝ)^(-q) := by
    calc
      _ = prob (prefixLaw T H G) badD := by
        rw [←rank_accepted_prefix_probability T H G (completeInitial_nodup N) badD]
        apply congrArg (prob (actualRankLaw T))
        funext z
        simp [badD,actualRankGate]
      _ ≤ _ := hDeepPrefix
  have hBaseRank : prob (actualRankLaw T) (fun z => !actualRankGate T H G A z) ≤
      5*(N:ℝ)^(-q) := hBase
  refine (prob_mono_on _ _ (fun z =>
    (!actualRankGate T H G D z) || (!actualRankGate T H G A z)) ?_).trans ?_
  · intro z _ hz
    by_cases hd : actualRankGate T H G D z = true
    · by_cases ha : actualRankGate T H G A z = true
      · have hd' : traceGood D 0 G (acceptedTrace H (scan G (rankList z)).2) :=
          of_decide_eq_true hd
        have ha' : traceGood A 0 G (acceptedTrace H (scan G (rankList z)).2) :=
          of_decide_eq_true ha
        have hs : actualRankGate T H G (offShortReleaseGood N) z = true :=
          decide_eq_true (off_thin_release_trace N 0 G _ (List.Sublist.refl _) hd' ha')
        simp [hs] at hz
      · simp [Bool.eq_false_of_not_eq_true ha]
    · simp [Bool.eq_false_of_not_eq_true hd]
  · exact (finite_prob_or_bound _ _ _).trans (by linarith only [hDeepRank,hBaseRank])

private theorem off_thin_thick_good_implies_sharp
    (N r i : ℕ) (a : ℝ) (G : Graph) (h : ordinaryThickGood N r a i G) :
    offLongRootSharpGuard N i G := by
  let z := ordinaryThickState i G
  have hi : i ≤ sharedBFLH N := h.1.1.1.1.1
  have hz : physicalCompleteStateOK N z := h.1.1.1.1.2.1
  have hd : ¬longInjectiveDegreeBad N z := fun hBad => h.2 (Or.inl hBad)
  have hs : longInjectiveStripe N z := not_not.mp (fun hBad => h.2 (Or.inr hBad))
  exact ⟨(sharedBFLBeforeStrips_iff N canonicalBFLM longInjectiveGamma z).mpr ⟨hi,hz,hs⟩,hd⟩

/-- The loss from strengthening the original guard at a deterministic
accepted step is charged on the same rank. The new t4 event has the
gradient exponent, while the old event retains its original exponent
and its same r-dependent triple bound. -/
theorem off_thin_joint_guard_rank_loss (q : ℝ) (hq : 0 ≤ q) :
    ∀ᶠ N : ℕ in atTop, ∀ i ≤ lowerCommonSteps N, ∀ r a,
      let T := physicalCompleteOffers N
      let G := physicalCompleteGraph N
      prob (actualRankLaw T) (fun z =>
        actualRankGate T i G (degreeGateStrongPrefix N r a) z &&
        !actualRankGate T i G (offLongRootJointGuard r N) z) ≤ 15*(N:ℝ)^(-q) := by
  have hγ : 0 < nativeGradientA := by norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  have hγ' : nativeGradientA < canonicalBFLGamma := by
    norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  filter_upwards [off_thin_full_release_rank_tail q hq,
    t4_eventually_cut_gate hγ hγ' q hq,
    eventually_ordinary_actual_add_sharp_guard q hq] with N hRelease hGradient hSharp
  intro i hi r a T G
  let H := lowerCommonSteps N
  let O := degreeGateStrongPrefix N r a
  let A := ordinaryThickGood N r a
  let K := t4ActualGood N nativeGradientA
  let Q := offLongRootJointGuard r N
  let released := actualRankGate T H G (offShortReleaseGood N)
  let refined := actualRankGate T H G K
  let lost := fun z => actualRankGate T i G O z && !actualRankGate T i G A z
  refine (prob_mono_on _ _ (fun z => ((!released z) || (!refined z)) || lost z) ?_).trans ?_
  · intro z _ hz
    by_cases hR : released z = true
    · by_cases hK : refined z = true
      · have hO : actualRankGate T i G O z = true := (Bool.and_eq_true_iff.mp hz).1
        by_cases hA : actualRankGate T i G A z = true
        · let w := acceptedTrace i (scan G (rankList z)).2
          have hR' : traceGood (offShortReleaseGood N) 0 G w :=
            ordinary_actual_accepted_guard_prefix _ H i 0 hi G _ (of_decide_eq_true hR)
          have hK' : traceGood K 0 G w :=
            ordinary_actual_accepted_guard_prefix _ H i 0 hi G _ (of_decide_eq_true hK)
          have hA' : traceGood A 0 G w := of_decide_eq_true hA
          have hQ' : traceGood Q 0 G w :=
            traceGood_pointwise_mono (fun j F hF => by
              exact ⟨hF.1,off_thin_thick_good_implies_sharp N r j a F hF.2.2,
                hF.2.1,hF.2.2.1.2⟩) i 0 G w
              (off_thin_trace_inter _ _ 0 G w hR'
                (off_thin_trace_inter _ _ 0 G w hK' hA'))
          have hQ : actualRankGate T i G Q z = true := decide_eq_true hQ'
          change (actualRankGate T i G O z && !actualRankGate T i G Q z) = true at hz
          simp [hQ] at hz
        · simp [lost,hO,Bool.eq_false_of_not_eq_true hA]
      · simp [Bool.eq_false_of_not_eq_true hK]
    · simp [Bool.eq_false_of_not_eq_true hR]
  · have hS : prob (actualRankLaw T) lost ≤ 3*(N:ℝ)^(-q) := hSharp i hi r a
    have hR : prob (actualRankLaw T) (fun z => !released z) ≤ 7*(N:ℝ)^(-q) := hRelease
    have hK : prob (actualRankLaw T) (fun z => !refined z) ≤ 5*(N:ℝ)^(-q) := hGradient
    refine (finite_prob_or_bound _ _ _).trans ?_
    refine (add_le_add_right (finite_prob_or_bound _ _ _) _).trans ?_
    linarith only [hR,hK,hS]

#print axioms off_thin_full_release_rank_tail
#print axioms off_thin_joint_guard_rank_loss

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
