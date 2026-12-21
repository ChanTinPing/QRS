module

public import TrueFourCycleLongInjectiveActualFrameChoice
public import BookPrivateCavitySameMStaticTrueDegreeGateHostForkCode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Read the exact unchanged common raw prefix and last actual birth
from the compatible record. All earlier labels are paid in the
forward roster rather than approximated at the local fork. -/
theorem longInjective_native_frame_counted_trunk
    {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) (d a b : ℕ) (he : e.val.1<e.val.2)
    (p : F.Native d a b)
    (hAll : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) e.val none
      (((D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw)++p.2.val.val.1.val.val.2.1.1)) :
    let T := liveProposals (physicalCompleteOffers N) G
    let W := (D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw
    (W,F.birth.val)∈longInjectiveLastBirthRoster T k e.val none (longInjectiveEdgeEnds e.val) ∧
      (edge F.anchor F.leftStart,edge F.anchor F.rightStart,F.anchor)∈
        longInjectiveActualForkRoles F.pivot.val F.birth.val := by
  intro T W
  let hw : ∀ t∈T,Eligible G t := fun _ ht=>(mem_filter.mp ht).2
  let z := p.2.val.val.1.val.val
  obtain ⟨P,hP⟩ := p.2.property.2
  obtain ⟨A,B,hL,_,_,_,_,_,_,_,_,_,_⟩ := hP
  have hA := (degree_gate_allowed_word_append T e.val none W z.2.1.1).mp hAll
  have hPath := off_native_trunk_chain_reverse hw D F.pivot e F.trunkChain
  have hEnd := off_native_decorated_raw_end hw _ e F.pivot hPath
  rw [hEnd,hL] at hA
  have hBirth : F.birth.val∈degreeGateFirstOffers T F.pivot.val (degreeGateWordLast none W) :=
    mem_filter.mpr ⟨hA.2.1,hA.2.2.1,hA.2.2.2.1⟩
  have hPivot : F.pivot∈physicalFace G T hw F.birth :=
    (mem_physicalFace G T hw F.birth F.pivot).mpr (mem_faceEdges.mpr F.pivotInBirth)
  have H := (longInjective_native_trunk_roster_iff hw e F.pivot he D F.trunkChain
    F.birth hPivot hA.1 hBirth).mp
      ((longInjective_original_noBad_iff F.pivot (faceVerts F.birth.val)
        (D.map OffNativeTrunkStep.move)).mpr ⟨F.trunkNodup,F.trunkAvoidsBirth⟩)
  rw [F.trunkLength] at H
  refine ⟨H,(longInjective_actual_fork_roles_mem _ _ _).mpr ⟨F.leftChild,F.rightChild,?_,?_⟩⟩
  · rw [longInjective_edge_ends]
    simp
  · rw [longInjective_edge_ends]
    simp

theorem longInjective_reverse_trunk_unique_of_raw
    {G : Graph} {T : Finset Offer} (hw : ∀ t∈T,Eligible G t)
    (e f g : CutEdge G) (D D' : List (OffNativeTrunkStep G T))
    (hD : offNativeTrunkChain hw f D e) (hD' : offNativeTrunkChain hw g D' e)
    (h : (D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw =
      (D'.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw) :
    f=g ∧ D=D' := by
  let P := D.reverse.map OffNativeTrunkStep.flip
  let P' := D'.reverse.map OffNativeTrunkStep.flip
  have hP := off_native_trunk_chain_reverse hw D f e hD
  have hP' := off_native_trunk_chain_reverse hw D' g e hD'
  have hObs := off_native_decorated_raw_injective hw P P' e f g hP hP' h
  refine ⟨Subtype.ext ((off_native_decorated_raw_end hw P e f hP).symm.trans
    ((congrArg (degreeGateWordEnd e.val) h).trans (off_native_decorated_raw_end hw P' e g hP'))),?_⟩
  have H := congrArg (fun W : List (OffNativeTrunkStep G T)=>W.reverse.map OffNativeTrunkStep.flip) hObs
  simpa only [P,P',off_native_trunk_reverse_involution] using H

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
