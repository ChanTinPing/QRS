module

public import TrueFourCycleLongInjectiveTrunkRosterExact
public import TrueFourCycleIndependentOffShortDecoratedTrunkEquiv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- The original reverse old-label test is exactly the forward
fresh roster, once the literal original parent-omitting words are
in view. This version does not silently reconstruct their legality
from the support count. -/
theorem longInjective_native_trunk_roster_iff {G : Graph} {T : Finset Offer}
    (hw : ∀ s∈T,Eligible G s) (e f : CutEdge G)
    (hSort : e.val.1<e.val.2)
    (D : List (OffNativeTrunkStep G T)) (hD : offNativeTrunkChain hw f D e)
    (t : CutFace T) (ht : f∈physicalFace G T hw t)
    (hA : degreeGateAllowedWord T e.val none
      ((D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw))
    (hType : t.val∈degreeGateFirstOffers T f.val
      (degreeGateWordLast none ((D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw))) :
    (∀ j,¬offFreshActualBadLabelAt (f,faceVerts t.val) (D.map OffNativeTrunkStep.move) j) ↔
      (((D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw),t.val)∈
        longInjectiveLastBirthRoster T D.length e.val none (longInjectiveEdgeEnds e.val) := by
  let P := D.reverse.map OffNativeTrunkStep.flip
  let W := P.map OffNativeTrunkStep.raw
  let L := longInjectiveRawLastBirths e.val W t.val
  let B := longInjectiveBackwardBirths f (D.map OffNativeTrunkStep.move)
  have hP := off_native_trunk_chain_reverse hw D f e hD
  have hLen : W.length=D.length := by simp [W,P]
  have hEnd := off_native_decorated_raw_end hw P e f hP
  have hB : B.length=D.length := by
    unfold B
    rw [longInjective_trunk_births_backward hw D f e hD]
    simp [longInjectiveTrunkBirths]
  have hL : L=longInjectiveTrunkBirths P++[degreeGateThird f.val t.val] := by
    unfold L W
    rw [longInjectiveRawLastBirths,longInjective_decorated_raw_births hw P e f hP,hEnd]
  have hLL : L.length=B.length+1 := by simp [hL,hB,longInjectiveTrunkBirths,P]
  have hJoin := longInjective_trunk_true_support_join hw e f P hP t ht
  dsimp only at hJoin
  have hRev : P.reverse.map OffNativeTrunkStep.flip=D := off_native_trunk_reverse_involution D
  rw [hRev,←hL] at hJoin
  have hCE : (longInjectiveEdgeEnds e.val).card=2 := by
    simp [longInjectiveEdgeEnds,hSort.ne]
  have hDir := longInjective_trunk_fresh_direction (longInjectiveEdgeEnds e.val) (faceVerts t.val)
    L B hCE (faceVerts_card t.val) hLL hJoin
  rw [longInjective_original_noBad_iff,
     longInjective_last_birth_roster_iff T D.length e.val none (longInjectiveEdgeEnds e.val) W t.val]
  change (B.Nodup ∧ (∀ v∈B,v∉faceVerts t.val)) ↔
    W.length=D.length ∧ degreeGateAllowedWord T e.val none W ∧
      t.val∈degreeGateFirstOffers T (degreeGateWordEnd e.val W) (degreeGateWordLast none W) ∧
      L.Nodup ∧ ∀ v∈L,v∉longInjectiveEdgeEnds e.val
  rw [hEnd]
  exact ⟨fun H=>⟨hLen,hA,hType,hDir.mpr H⟩,fun H=>hDir.mp H.2.2.2⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
