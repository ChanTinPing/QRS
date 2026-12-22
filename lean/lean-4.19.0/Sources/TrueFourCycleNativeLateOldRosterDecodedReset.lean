module

public import TrueFourCycleNativeLateDecodedOldCaller
public import TrueFourCycleNativeLateOldRosterClockOrder
@[expose] public section

/-! For a paying old ordinary row, both its incoming priority type
and its original parent are part of the same decoded preplant.
The reset call is therefore the fixed two-spoke request of the
parent birth. No later old choices or unseen clock values occur
in that request. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B B' m : ℕ}

theorem registered_word_member_is_a_retained_birth_type
    (L : BirthLog m) (M : Finset Edge) (ban : Finset Offer)
    {e : Edge} {w : List (OfferType (trimOffers os ban))}
    (hw : RegisteredPortWord L ban e w) (he : e∈L.asResourceForest.retain M) :
    ∀ T∈w,∃ j∈L.retainedBirths M,faceVerts T.val=L.birthVertices j := by
  classical
  induction hw with
  | root => simp
  | @born i b u w hShape hOld ih =>
    intro T hT
    rcases List.mem_cons.mp hT with rfl|hT
    · exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,he⟩,hShape⟩
    · exact ih (L.asResourceForest.retain_closed M _ he _ (L.resourceParent_birth i b)) _ hT

theorem take_reverse_mem_original {A : Type*} {w : List A} {i : ℕ} {a : A}
    (h : a∈(w.reverse.take i).reverse) : a∈w :=
  List.mem_reverse.mp (List.mem_of_mem_take (List.mem_reverse.mp h))

set_option maxHeartbeats 4400000 in
theorem actual_old_paid_row_reset_and_pin_exactly_in_decoded_preplant
    (L : BirthLog m) (M : Finset Edge) (ban assayBan : Finset Offer)
    (hClean : L.extra=∅)
    (hAssay : ∀ T∈os,T∈assayBan↔faceEdges T⊆preplantRetainedPairs L (L.retainedBirths M))
    (q : Edge) (w : List (OfferType (trimOffers os ban)))
    (hW : RegisteredPortWord L ban q w) (hq : q∈L.asResourceForest.retain M)
    (i : ℕ) (hi : i + 1 < w.reverse.length) (hPos : 0 < i)
    (c : Call Root g os B) (o : Address Root g os B)
    (hHead : c.history.back.head?=c.parent)
    (hOff : o.2.val∉ban)
    (hClock : (w.reverse)[i]?=some (trimmedPresentType ban o.2 hOff))
    (hStem : privateCallWord ban c=w.reverse.take i)
    (hReg : ∀ e∈(physicalCall c).focus,RegisteredPortWord L ban e (ordinaryPrivateTail ban c.history.back))
    (hPair : ordinaryPrivateTail ban c.history.back≠[] →
      ∃ j,(physicalCall c).focus={L.bornEdge j false,L.bornEdge j true}) :
    o.2.val∈assayBan ∧
      ∃ p : OfferType os,
        c.parent=some p ∧ p.val∈assayBan ∧
        some p.val=(w.reverse.take i).getLast?.map (fun T=>T.val) ∧
        trimPhysicalReset assayBan B' c=rootCall () (decodedHostWordHeadFocus (g:=g)
          (retainedPhysicalBirthRows L M) p.val) := by
  classical
  have hNo : ordinaryPrivateTail ban c.history.back≠[] := by
    intro he
    have hL := congrArg List.length hStem
    simp only [privateCallWord,he,List.reverse_nil,List.length_nil,List.length_take,
      min_eq_left (by omega : i≤w.reverse.length)] at hL
    omega
  have hClockMem : trimmedPresentType ban o.2 hOff∈w :=
    List.mem_reverse.mp (List.mem_of_getElem? hClock)
  have hGone : o.2.val∈assayBan := (hAssay _ (List.mem_toFinset.mp o.2.property)).mpr
    (registered_word_faces_inside_retained L M hClean hW hq _ hClockMem)
  obtain ⟨z,hF⟩ := hPair hNo
  have hF₀ : L.bornEdge z false∈(physicalCall c).focus := by simp only [hF,Finset.mem_insert_self]
  obtain ⟨p,trail,hW₀⟩ : ∃ p : OfferType os,∃ ts,c.history.back=p::ts := by
    cases hH : c.history.back with
    | nil => exact (hNo (by simp [hH,ordinaryPrivateTail])).elim
    | cons p ts => exact ⟨p,ts,rfl⟩
  have hPar : c.parent=some p := by simpa only [hW₀,List.head?_cons] using hHead.symm
  have hp : p.val∉ban := by
    intro h
    exact hNo (by simp [ordinaryPrivateTail,hW₀,h])
  let T := trimmedPresentType ban p hp
  let ts := ordinaryPrivateTail ban trail
  have hW₁ : ordinaryPrivateTail ban c.history.back=T::ts := by
    rw [hW₀,ordinaryPrivateTail,dite_eq_right hp]
  have hHeadIn : T∈w := by
    apply take_reverse_mem_original (i:=i)
    rw [←hStem,privateCallWord,List.reverse_reverse,hW₁]
    exact List.mem_cons_self
  have hPGone : p.val∈assayBan := (hAssay _ (List.mem_toFinset.mp p.property)).mpr
    (registered_word_faces_inside_retained L M hClean hW hq _ hHeadIn)
  obtain ⟨u,hu,hU⟩ := registered_word_member_is_a_retained_birth_type L M ban hW hq T hHeadIn
  have hRet : ∃ e∈(physicalCall c).focus,e∈L.asResourceForest.retain M := by
    have hR := hReg _ hF₀
    rw [hW₁] at hR
    have hh : faceVerts T.val=L.birthVertices z := by
      generalize hf : L.bornEdge z false=a at hR
      generalize ht : T::ts=u' at hR
      cases hR with
      | root => cases ht
      | @born k b v ws hShape _ =>
        have hk : (z,false)=(k,b) := L.birth_code_injective hf
        have hz : z=k := congrArg Prod.fst hk
        have hv : T=v := Option.some.inj (congrArg List.head? ht)
        rw [hv,hz,hShape]
    have heq : u=z := L.birthVertices_injective (hU.symm.trans hh)
    subst u
    obtain ⟨_,b,hB⟩ := Finset.mem_filter.mp hu
    exact ⟨L.bornEdge z b,by cases b <;> simp [hF],hB⟩
  have hCard : c.focus.card=2 := by
    have hNe : L.bornEdge z false≠L.bornEdge z true := by
      intro he
      have hN : (z,false)=(z,true) := L.birth_code_injective he
      exact Bool.noConfusion (congrArg Prod.snd hN)
    have hC := congrArg Finset.card hF
    change (physicalFocus c.focus).card=_ at hC
    simpa only [physicalFocus,Finset.card_map,Finset.card_pair hNe] using hC
  refine ⟨hGone,p,hPar,hPGone,?_,?_⟩
  · rw [←hStem,privateCallWord,List.getLast?_reverse,hW₁]
    rfl
  · exact reset_old_paid_assay_is_fixed_by_decoded_head L M ban assayBan c p hPar hPGone hp ts
      hCard (by simpa only [hW₁] using hReg) hRet

end
end JSP960.TrueFourCycle
