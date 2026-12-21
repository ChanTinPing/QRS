module

public import TrueFourCycleIndependentOffShortGivenBackChainFootprint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- The actual zero test in 9dda6b66 is equivalent to the two tests
on exactly the same finite incidence word in e5248460. The full
pasted raw words, not a separate chosen atlas, determine the comparison. -/
theorem off_short_actual_given_chain_compatibility_iff
    (N d : ℕ) (G : Graph) (base τ : Offer)
    (e f : CutEdge G) (hSort : ∀ j : CutEdge G,j.val.1≤j.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (W V : DegreeGateWord)
    (D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
    let P := (D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw
    let U := offNativePairFootprint f.val W V
    let s : OffFreshBackwardState G := (f,U)
    offNativeTrunkChain hw f D e →
    offShortOriginalAdmitted T e.val d D.length τ (P++W) (P++V) →
    W≠V → W≠[] → degreeGateAllowedWord T f.val none W →
    U.card≤2+W.length+(V.length-1) →
    (((offShortActualFootprintTable N d D.length G base τ e hSort (P++W) (P++V)).fullZero ∧
      offShortTrueNonnested τ (P++W) (P++V)) ↔
      (U.card=2+W.length+(V.length-1) ∧
       (∀ i,¬offFreshActualBadLabelAt s (D.map OffNativeTrunkStep.move) i) ∧
       offShortTrueNonnested τ W V)) := by
  intro T hw P U s hD hA hNe hW hAW hU
  have hp : P.length=D.length := by simp [P]
  have hF : degreeGateWordEnd e.val P=f.val :=
    off_native_decorated_raw_end hw _ e f (off_native_trunk_chain_reverse hw D f e hD)
  have hAllowed : degreeGateAllowedWord T e.val none P :=
    ((off_native_allowed_word_glue T e.val none P W).mp hA.1.1).1
  have hRead := off_short_given_back_chain_footprint hw hSort e f D hD W V hAllowed hW hAW
  have hTest := off_short_raw_graft_card_zero_iff e P W V (D.map OffNativeTrunkStep.move) s
    (by simp [hp]) (by simp only [s,U,hF]) hU hRead
  rw [off_short_actual_zero_table_iff_raw_card N d D.length G base τ e hSort _ _ he hA
      (fun h=>hNe (List.append_cancel_left h)),
      off_short_true_nonnested_common_prefix]
  rw [←hp]
  have hTest' : (offNativePairFootprint e.val (P++W) (P++V)).card =
      2+(P++W).length+((P++V).length-(P.length+1)) ↔
      U.card=2+W.length+(V.length-1) ∧
      ∀ i,¬offFreshActualBadLabelAt s (D.map OffNativeTrunkStep.move) i := by
    simpa only [hF,U] using hTest
  rw [hTest',and_assoc]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
