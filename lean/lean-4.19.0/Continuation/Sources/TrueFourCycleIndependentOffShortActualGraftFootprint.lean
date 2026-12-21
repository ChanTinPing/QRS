module

public import TrueFourCycleIndependentOffShortActualDecoratedGraft
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

/-- Actual rooted word graft and the compatible backward label
test now read the identical physical footprint, on one host. -/
theorem off_short_native_graft_backward_footprint
    (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ)
    (hSort : ∀ e : CutEdge G,e.val.1≤e.val.2)
    (e : CutEdge G) (P W V : DegreeGateWord)
    (hP : degreeGateAllowedWord T e.val none P)
    (hW : W≠[])
    (hAW : degreeGateAllowedWord T (degreeGateWordEnd e.val P) none W) :
    ∃ (f : CutEdge G) (B : List (OffFreshBackwardMove G T)),
      f.val=degreeGateWordEnd e.val P ∧ B.length=P.length ∧
      let U := offNativePairFootprint f.val W V
      let s : OffFreshBackwardState G := (f,U)
      offFreshActualBackwardLegal hw s B ∧
      offNativePairFootprint e.val (P++W) (P++V) =
        U∪(offNativeBackwardNewLabels s B).toFinset := by
  obtain ⟨D,f,hD,hRaw,hf⟩ := off_native_actual_forward_decorate G T hw P e none hP
  let B := (D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.move
  let U := offNativePairFootprint f.val W V
  let s : OffFreshBackwardState G := (f,U)
  have hRev : offNativeTrunkChain hw f (D.reverse.map OffNativeTrunkStep.flip) e :=
    off_native_trunk_chain_reverse hw D e f hD
  have hLeg := off_native_decorated_moves_legal hw (D.reverse.map OffNativeTrunkStep.flip) s e hRev
  have h₁ : f.val.1∈U := by simp [U,offNativePairFootprint]
  have h₂ : f.val.2∈U := by simp [U,offNativePairFootprint]
  have hB : offBackwardFacesUnion B=offRawFaceVerts P := by
    rw [off_native_decorated_faces_read,off_native_decorated_faces_reverse,hRaw]
  refine ⟨f,B,hf,?_,hLeg,?_⟩
  · have hl := congrArg List.length hRaw
    simpa [B] using hl
  · have hRead := off_native_backward_true_face_footprint hw hSort B s h₁ h₂ hLeg
    change U∪(offNativeBackwardNewLabels s B).toFinset=U∪offBackwardFacesUnion B at hRead
    rw [hB] at hRead
    rw [off_short_raw_pair_footprint_graft T e.val P W V hP hW hAW,←hf]
    exact hRead.symm

end
end JSP960.TrueFourCycle
