module

public import TrueFourCycleIndependentOffShortCompatibleExactBackFibre
public import TrueFourCycleIndependentOffShortTableRawCard
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Use the *given actual decorated path* on both sides, rather than
a new existential witness for the same root pair. This is needed to
tie the finite clean subset to the native canonical footprint. -/
theorem off_short_given_back_chain_footprint
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (e f : CutEdge G) (D : List (OffNativeTrunkStep G T))
    (hD : offNativeTrunkChain hw f D e) (W V : DegreeGateWord) :
    let P := (D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw
    let U := offNativePairFootprint f.val W V
    let s : OffFreshBackwardState G := (f,U)
    degreeGateAllowedWord T e.val none P →
    W≠[] → degreeGateAllowedWord T f.val none W →
    offNativePairFootprint e.val (P++W) (P++V) =
      U∪(offNativeBackwardNewLabels s (D.map OffNativeTrunkStep.move)).toFinset := by
  intro P U s hP hW hAW
  have hF : degreeGateWordEnd e.val P=f.val :=
    off_native_decorated_raw_end hw _ e f (off_native_trunk_chain_reverse hw D f e hD)
  have hLeg := off_native_decorated_moves_legal hw D s e hD
  have hf₁ : f.val.1∈U := by simp [U,offNativePairFootprint]
  have hf₂ : f.val.2∈U := by simp [U,offNativePairFootprint]
  have hEq := off_native_backward_true_face_footprint hw hSort
    (D.map OffNativeTrunkStep.move) s hf₁ hf₂ hLeg
  change U∪(offNativeBackwardNewLabels s (D.map OffNativeTrunkStep.move)).toFinset =
    U∪offBackwardFacesUnion (D.map OffNativeTrunkStep.move) at hEq
  rw [off_native_decorated_faces_read,←off_native_decorated_faces_reverse] at hEq
  rw [off_short_raw_pair_footprint_graft T e.val P W V hP hW (hF.symm ▸ hAW),hF]
  exact hEq.symm

end
end JSP960.TrueFourCycle