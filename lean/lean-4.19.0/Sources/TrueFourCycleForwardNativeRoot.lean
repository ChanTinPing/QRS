module

public import TrueFourCycleForwardBirthOrdinal
public import BookJointSurvivalAssayEvidence
@[expose] public section

/-! Extract the native paired root, its physical parent omission, and the
common resource rank from the actual forward ledger. No argument treats
the two distinct born resources as two different triangle clocks. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem forward_birth_record_is_native_pair
    (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (seen : Finset ℕ) (seed : Finset Edge) (hSeed : seed⊆within seen g.toFinset)
    (full : List (Action C O)) (hFull : Chronology P seen full)
    (J : ForwardPaidJob O C) (hCat : J.offer∈P.catalog J.caller)
    (nowSeen : Finset ℕ) (hCov : coversFocus nowSeen (P.data J.caller).focus)
    (hFresh : (visit P J.caller J.offer).third∉nowSeen)
    (j : Fin (firstIntroductions seen (timelineVisits P full)).length)
    (hGet : (firstIntroductions seen (timelineVisits P full)).get j=visit P J.caller J.offer)
    (offers : Finset Offer) :
    let L := hFull.birthLog P hHost hCanon hSeed
    let root := P.next J.offer
    (P.data root).focus={L.bornEdge j false,L.bornEdge j true} ∧
    (P.data root).parent=some (P.kind J.offer) ∧
    faceVerts (P.kind J.offer)=L.birthVertices j ∧
    (∀ e∈(P.data root).focus,L.resourceRank e=L.rank (L.label j)) ∧
    (L.extra=∅ → NativeFocus P L offers root) := by
  intro L root
  have hf := fresh_child_is_two_spokes P (fun e he => hCanon e (List.mem_toFinset.mpr he))
    hCat hCov hFresh
  have hE (b : Bool) : L.bornEdge j b =
      edge (visit P J.caller J.offer).third ((visit P J.caller J.offer).pivot b) := by
    change edge ((firstIntroductions seen (timelineVisits P full)).get j).third
      (((firstIntroductions seen (timelineVisits P full)).get j).pivot b) = _
    rw [hGet]
  have hF : (P.data root).focus={L.bornEdge j false,L.bornEdge j true} := by
    rw [hE false,hE true]
    exact hf
  have hPar := P.childParent J.caller J.offer hCat
  have hB : faceVerts (P.kind J.offer)=L.birthVertices j := by
    rw [←(visit_spec P hCat).1,(visit P J.caller J.offer).verts]
    change _ = {((firstIntroductions seen (timelineVisits P full)).get j).third,
        ((firstIntroductions seen (timelineVisits P full)).get j).pivot false,
        ((firstIntroductions seen (timelineVisits P full)).get j).pivot true}
    rw [hGet]
  refine ⟨hF,hPar,hB,born_pair_rank_level P L j hF,?_⟩
  intro h0 e he
  have hM : L.repairMarks offers=∅ := by
    have hE0 : L.asEnrollment.extra=∅ := h0
    simp [BirthLog.repairMarks,BirthLog.incidentBirthMarks,oneExtraContacts,
      multiExtraContacts,hE0,h0,extraSupport]
  have hb (b : Bool) : L.bornEdge j b∈L.ordinary ∧
      L.bornEdge j b∉L.repairMarks offers ∧
      (L.bornEdge j b∉L.seed → ∃ T,(P.data root).parent=some T ∧ L.ownsType (L.bornEdge j b) T) :=
    ⟨L.bornEdge_ordinary j b,by rw [hM]; simp,
      fun _ => ⟨P.kind J.offer,hPar,j,b,rfl,hB⟩⟩
  rw [hF] at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl
  · exact hb false
  · exact hb true

end
end JSP960.TrueFourCycle
