module

public import TrueFourCycleNativeLateExteriorCapture
public import TrueFourCycleNativeLateActualOldRoster
public import TrueFourCycleNativeLateOldRosterDecodedReset
@[expose] public section

/-! Every old attachment is read from the chart itself. For a
nonempty old decoded word, its first physical face together with
the induced seed determines its tag. In particular the number
of prefix phase choices is bounded by the number of endpoint
marks, not by the number of retained births. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def intrinsicOldAttachment (g : Graph) (seed : Finset Edge) (T : Offer) : Option (HostEdge g) := by
  classical
  exact if h : ∃ a : HostEdge g,a.val∈seed ∧ a.val∈faceEdges T then some h.choose else none

theorem incoming_word_head_matches_earliest_logical_face
    (ban : Finset Offer) (e : HostEdge g) (o : Address Root g os B) (ho : o.2.val∉ban) :
    ((addressGateWord (logicalPrivateAddress ban e o ho)).head?).map (fun T=>T.val)=
      some (earliestLogicalFace ban o) := by
  rw [private_read_word_eq,List.head?_append,privateCallWord,List.head?_reverse]
  unfold earliestLogicalFace
  cases (ordinaryPrivateTail ban o.1.history.back).getLast? <;> rfl

theorem actual_old_read_tag_is_intrinsic_to_first_word_face
    (seed : Finset Edge) (ban : Finset Offer)
    (e : HostEdge g) (old : CatalogTape Root g os B)
    (w : List (OfferType (trimOffers os ban))) (hW : OldPrivateReadWord seed ban e old w) :
    w.head?.bind (fun T=>intrinsicOldAttachment g seed T.val)=some e := by
  obtain ⟨c,o,ho,hOff,hTag,hWord⟩ := hW
  rw [←hWord]
  have hEq := incoming_word_head_matches_earliest_logical_face ban e o hOff
  change ((addressGateWord (logicalPrivateAddress ban e o hOff)).head?).bind
    (intrinsicOldAttachment g seed ∘ (fun T : OfferType (trimOffers os ban)=>T.val))=_
  rw [←Option.bind_map, hEq]
  exact hTag

def decodedOldRosterWord (seed : Finset Edge) (ban : Finset Offer)
    (rows : Finset (ℕ×Edge)) (marks : Finset Edge) (a : Edge) :
    List (OfferType (trimOffers os ban)) :=
  (decodedOldWord seed ban rows marks a).getD []

def decodedOldRosterAttachment (seed : Finset Edge) (ban : Finset Offer)
    (rows : Finset (ℕ×Edge)) (marks : Finset Edge) (fallback : HostEdge g) (a : Edge) : HostEdge g :=
  (((decodedOldRosterWord (os:=os) seed ban rows marks a).head?).bind
    (fun T=>intrinsicOldAttachment g seed T.val)).getD fallback

set_option maxHeartbeats 2600000 in
theorem actual_chart_recovers_all_old_mark_words_and_tags
    (L : BirthLog m) (ban : Finset Offer)
    (old : CatalogTape Root g os B)
    (rows : Finset (ℕ×Edge)) (marks : Finset Edge) (fallback : HostEdge g)
    (hRows : retainedPhysicalBirthRows L marks=rows) (hM : marks⊆L.ordinary)
    (hWords : ∀ a∈marks,∃ w : List (OfferType (trimOffers os ban)),
      RegisteredPortWord L ban a w ∧
      (w=[] ∨ ∃ e : HostEdge g,OldPrivateReadWord L.seed ban e old w.reverse)) :
    (∀ a∈marks,RegisteredPortWord L ban a
      (decodedOldRosterWord (os:=os) L.seed ban rows marks a).reverse) ∧
    (∀ a∈marks,decodedOldRosterWord (os:=os) L.seed ban rows marks a≠[] →
      OldPrivateReadWord L.seed ban
        (decodedOldRosterAttachment (os:=os) L.seed ban rows marks fallback a) old
        (decodedOldRosterWord (os:=os) L.seed ban rows marks a)) := by
  have hDec (a : Edge) (ha : a∈marks) :
      ∃ w : List (OfferType (trimOffers os ban)),
        RegisteredPortWord L ban a w ∧
        (w=[] ∨ ∃ e : HostEdge g,OldPrivateReadWord L.seed ban e old w.reverse) ∧
        decodedOldRosterWord L.seed ban rows marks a=w.reverse := by
    obtain ⟨w,hR,hV⟩ := hWords a ha
    have hRead := actual_ordinary_frontier_mark_decodes_from_rows L ban rows marks a w.reverse
      hRows ha (hM ha) (by simpa only [List.reverse_reverse] using hR)
    exact ⟨w,hR,hV,by simp [decodedOldRosterWord,hRead]⟩
  constructor
  · intro a ha
    obtain ⟨w,hReg,_,hw⟩ := hDec a ha
    simpa only [hw,List.reverse_reverse] using hReg
  · intro a ha ha'
    obtain ⟨w,_hReg,hOld,hw⟩ := hDec a ha
    rcases hOld with h|⟨e,h⟩
    · exact (ha' (by simp [hw,h])).elim
    · have hTag := actual_old_read_tag_is_intrinsic_to_first_word_face L.seed ban e old w.reverse h
      simpa only [decodedOldRosterAttachment,hw,hTag,Option.getD_some] using h

end
end JSP960.TrueFourCycle
