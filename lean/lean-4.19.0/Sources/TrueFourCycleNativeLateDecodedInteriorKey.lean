module

public import TrueFourCycleNativeLateOldIntrinsicTags
public import TrueFourCycleNativeLateOldMixedAssayBank
@[expose] public section

/-! The scoped old read key and its physically trimmed assay
are both determined by the same decoded word and birth rows.
A fixed phase supplies the replica; no extra address choice
is associated with an internal word position. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B B' m : ℕ}

def decodedInteriorLogicalCall (ban : Finset Offer) (e : HostEdge g)
    (rows : Finset (ℕ×Edge)) (pre : List (OfferType (trimOffers os ban))) :
    Call Unit g (trimOffers os ban) B := by
  classical
  exact if h : pre.length≤B then
    ⟨(),⟨pre.reverse,by simpa only [List.length_reverse] using h⟩,
      match pre.getLast? with
      | none => {e}
      | some p => decodedHostWordHeadFocus rows p.val,
      pre.reverse.head?⟩
  else rootCall () {e}

theorem old_interior_logical_caller_is_exact_decoded_call
    (L : BirthLog m) (M : Finset Edge) (ban assayBan : Finset Offer)
    (hClean : L.extra=∅)
    (hAssay : ∀ T∈os,T∈assayBan↔faceEdges T⊆preplantRetainedPairs L (L.retainedBirths M))
    (q : Edge) (w : List (OfferType (trimOffers os ban)))
    (hW : RegisteredPortWord L ban q w) (hq : q∈L.asResourceForest.retain M)
    (i : ℕ) (hi : i + 1 < w.reverse.length) (hPos : 0 < i)
    (c : Call Root g os B) (o : Address Root g os B) (hCaller : o.1=c)
    (hHead : c.history.back.head?=c.parent)
    (hOff : o.2.val∉ban) (e : HostEdge g)
    (hTag : logicalSeedPort L.seed ban o=some e)
    (hClock : (w.reverse)[i]?=some (trimmedPresentType ban o.2 hOff))
    (hStem : privateCallWord ban c=w.reverse.take i)
    (hReg : ∀ e∈(physicalCall c).focus,RegisteredPortWord L ban e (ordinaryPrivateTail ban c.history.back))
    (hPair : ordinaryPrivateTail ban c.history.back≠[] →
      ∃ j,(physicalCall c).focus={L.bornEdge j false,L.bornEdge j true}) (rep : Rep) :
    o.2.val∈assayBan ∧
      ∃ p : OfferType (trimOffers os ban),
        (w.reverse.take i).getLast?=some p ∧
        trimPhysicalReset assayBan B' c=rootCall () (decodedHostWordHeadFocus (g:=g)
          (retainedPhysicalBirthRows L M) p.val) ∧
        predictableScopedReplayClock L.seed ban o rep =
          (.inr (e,(decodedInteriorLogicalCall ban e (retainedPhysicalBirthRows L M) (w.reverse.take i),
            trimmedPresentType ban o.2 hOff)),rep) := by
  classical
  obtain ⟨hGone,p,hPar,hPGone,hLast,hReset⟩ :=
    actual_old_paid_row_reset_and_pin_exactly_in_decoded_preplant (B':=B') L M ban assayBan
      hClean hAssay q w hW hq i hi hPos c o hHead hOff hClock hStem hReg hPair
  obtain ⟨p',hp'⟩ : ∃ p', (w.reverse.take i).getLast?=some p' := by
    cases hP : (w.reverse.take i).getLast? with
    | none => simp [hP] at hLast
    | some a => exact ⟨a,rfl⟩
  have hPval : p.val=p'.val := by rw [hp'] at hLast; exact Option.some.inj hLast
  refine ⟨hGone,p',hp',by rwa [←hPval],?_⟩
  have hTail : ordinaryPrivateTail ban c.history.back=(w.reverse.take i).reverse := by
    simpa only [privateCallWord,List.reverse_reverse] using congrArg List.reverse hStem
  have hNon : ordinaryPrivateTail ban c.history.back≠[] := by
    intro he
    have hn : (w.reverse.take i).reverse=[] := hTail.symm.trans he
    have hn' : w.reverse.take i=[] := by simpa using congrArg List.reverse hn
    rw [hn',List.getLast?_nil] at hp'
    cases hp'
  have hLen : (w.reverse.take i).length≤B := by
    have h := (ordinaryPrivateTail_length_le ban c.history.back).trans c.history.bounded
    rwa [hTail,List.length_reverse] at h
  have hF := congrArg Call.focus hReset
  change c.focus=decodedHostWordHeadFocus (retainedPhysicalBirthRows L M) p.val at hF
  have hDef : logicalPrivateReroot ban e c =
      decodedInteriorLogicalCall ban e (retainedPhysicalBirthRows L M) (w.reverse.take i) := by
    simp only [logicalPrivateReroot,hTail,hF,hPval,decodedInteriorLogicalCall,dite_eq_left hLen,hp']
    have hNN : (w.reverse.take i).reverse≠[] := hTail ▸ hNon
    simp only [hNN,ite_false]
  simp only [predictableScopedReplayClock,dite_eq_right hOff,hTag,logicalPrivateAddress,hCaller,hDef]

end
end JSP960.TrueFourCycle
