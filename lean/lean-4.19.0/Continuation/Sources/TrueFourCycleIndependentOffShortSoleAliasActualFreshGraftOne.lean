module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRowCount
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- For the genuine positive fresh wheel a clean backwards
incidence preserves exactly its one local alias. Conversely, a
new backwards collision cannot still lie in the original
one-defect cell. Formula is on the actual selected path footprint. -/
theorem off_short_fresh_actual_graft_exact_one_iff
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (hSort : ∀ e : CutEdge G,e.val.1≤e.val.2)
    (e f : CutEdge G) (D : List (OffNativeTrunkStep G T))
    (hD : offNativeTrunkChain hw f D e) (W V : DegreeGateWord)
    (hW : W≠[]) (hV : V≠[])
    (hAW : degreeGateAllowedWord T f.val none W)
    (hOne : (offNativePairFootprint f.val W V).card+1=2+W.length+(V.length-1)) :
    let P := (D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw
    let U := offNativePairFootprint f.val W V
    let s : OffFreshBackwardState G := (f,U)
    degreeGateAllowedWord T e.val none P →
    ((offNativePairFootprint e.val (P++W) (P++V)).card+1=
        2+(P++W).length+((P++V).length-(P.length+1)) ↔
      ∀ j,¬offFreshActualBadLabelAt s (D.map OffNativeTrunkStep.move) j) := by
  intro P U s hP
  have hRead := off_short_given_back_chain_footprint hw hSort e f D hD W V hP hW hAW
  change offNativePairFootprint e.val (P++W) (P++V)=
    U∪(offNativeBackwardNewLabels s (D.map OffNativeTrunkStep.move)).toFinset at hRead
  have hAdd := off_native_backward_compatibility_card (D.map OffNativeTrunkStep.move) s
  change (U∪(offNativeBackwardNewLabels s (D.map OffNativeTrunkStep.move)).toFinset).card=
    U.card+(D.map OffNativeTrunkStep.move).length ↔ _ at hAdd
  have hp : P.length=D.length := by simp [P]
  have hv : 1≤V.length := (List.length_pos_iff.mpr hV)
  change U.card+1=2+W.length+(V.length-1) at hOne
  rw [hRead,←hAdd]
  simp only [List.length_append,List.length_map]
  omega

end
end JSP960.TrueFourCycle
