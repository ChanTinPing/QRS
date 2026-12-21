module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshPositiveExact
public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRootGrouping
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Complete-row exactness at each actual original root and
retained depth. The representative supplies raw positive data
only; any restored fresh mark is readmitted on the same words. -/
theorem off_short_actual_fresh_root_complete_rows_exact
    (N d k a b L B : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (e : CutEdge G) (dial : ℝ)
    (hd : offShortReleaseCutoff L N<d) :
    let T := liveProposals (physicalCompleteOffers N) G
    (∑ z∈offShortFreshActualRootSelected N d k a b L B G base shared e,
      degreeGateNativeMarkedCoefficient N d G 1 dial z) =
      ∑ w∈offShortFreshActualFixedRootKeys N d k a b L B G base shared e,
        let f := degreeGateWordEnd e.val w.1
        ∑ z∈offShortActualCompleteFreshTipRow T e.val w.1 w.2 f.1 f.2,
          degreeGateNativeMarkedCoefficient N d G 1 dial z := by
  intro T
  apply off_short_actual_fresh_root_group_complete_rows N d k a b L B G base shared e dial
  intro w hw
  obtain ⟨z,hz,hw'⟩ := Finset.mem_image.mp hw
  obtain ⟨hZ,he⟩ := Finset.mem_filter.mp hz
  obtain ⟨hW,hV,hCanon,hEnd,hWL,hVL,hNe,hCut,hDef,hl,ha,hb,hJ,hBit,hRoot⟩ :=
    off_short_actual_fresh_selected_positive_exact N d k a b L B G base shared z hZ
  rw [←hw',←he]
  let f := degreeGateWordEnd z.1 z.2.1.1
  exact off_short_actual_complete_fresh_row_subset N d k a b L B G base shared z.1
    z.2.1.1 z.2.1.2 f.1 f.2 hRoot hWL hVL hNe hCut hW hV hCanon.symm
    (hEnd.trans hCanon.symm) hDef hl ha hb hJ hd hBit

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
