module

public import TrueFourCycleLongInjectiveTrunkRosterJoin
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- From a counted raw forward word recover the actual reverse trunk
and the identical true terminal fork offer. The earlier carrier is
not a substitute tree or an unconstrained word count. -/
theorem longInjective_actual_trunk_roster_lift {G : Graph} {T : Finset Offer}
    (hw : ∀ q∈T,Eligible G q) (e : CutEdge G) (hSort : e.val.1<e.val.2)
    (k : ℕ) (W : DegreeGateWord) (q : Offer)
    (hW : (W,q)∈longInjectiveLastBirthRoster T k e.val none (longInjectiveEdgeEnds e.val)) :
    ∃ (f : CutEdge G) (t : CutFace T) (D : List (OffNativeTrunkStep G T)),
      t.val=q ∧ D.length=k ∧ offNativeTrunkChain hw f D e ∧ f∈physicalFace G T hw t ∧
      (∀ j,¬offFreshActualBadLabelAt (f,faceVerts q) (D.map OffNativeTrunkStep.move) j) ∧
      ((D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw)=W := by
  obtain ⟨hlen,hA,hQ,_,_⟩ :=
    (longInjective_last_birth_roster_iff T k e.val none (longInjectiveEdgeEnds e.val) W q).mp hW
  obtain ⟨P,f,hP,hRaw,_⟩ := off_native_actual_forward_decorate G T hw W e none hA
  let D := P.reverse.map OffNativeTrunkStep.flip
  have hD := off_native_trunk_chain_reverse hw P e f hP
  have hRev : D.reverse.map OffNativeTrunkStep.flip=P := off_native_trunk_reverse_involution P
  have hW' : (D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw=W := by
    rw [hRev,hRaw]
  have hLen : D.length=k := by simpa [D] using (congrArg List.length hRaw).trans hlen
  have hE := off_native_decorated_raw_end hw P e f hP
  rw [hRaw] at hE
  rw [hE] at hQ
  let t : CutFace T := ⟨q,(mem_filter.mp hQ).1⟩
  have hT : f∈physicalFace G T hw t :=
    (mem_physicalFace G T hw t f).mpr (mem_faceEdges.mpr (mem_filter.mp hQ).2.2)
  have hNo := (longInjective_native_trunk_roster_iff hw e f hSort D hD t hT
    (hW'.symm ▸ hA) (hW'.symm ▸ hQ)).mpr (by rwa [hW',hLen])
  exact ⟨f,t,D,rfl,hLen,hD,hT,hNo,hW'⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
