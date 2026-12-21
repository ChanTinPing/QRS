module

public import TrueFourCycleNativeLateDecodedOldWord
public import TrueFourCycleNativeVariableOldCalls
@[expose] public section

/-! Fixed decoded old assay caller. A two-edge focus with a
nonempty registered old word must be the two spokes born by
its head. It cannot depend on which additional old candidates
were reviewed or on how the original call was reached. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {m : ℕ} {os : List Offer}

def decodedOldBirthRowFace (r : ℕ×Edge) : Finset ℕ :=
  insert r.1 (edgeEnds r.2)

def decodedOldBirthRowSpokes (r : ℕ×Edge) : Finset Edge :=
  {edge r.1 r.2.1,edge r.1 r.2.2}

def decodedOldWordHeadFocus (rows : Finset (ℕ×Edge)) (U : Offer) : Finset Edge :=
  (rows.filter (fun r=>decodedOldBirthRowFace r=faceVerts U)).biUnion decodedOldBirthRowSpokes

theorem decoded_old_birth_row_face_matches (L : BirthLog m) (i : Fin m) :
    decodedOldBirthRowFace (L.label i,L.pivot i)=L.birthVertices i := by
  simp [decodedOldBirthRowFace,BirthLog.birthVertices,BirthLog.pivot,edgeEnds_edge]

theorem decoded_old_birth_row_spokes_matches (L : BirthLog m) (i : Fin m) :
    decodedOldBirthRowSpokes (L.label i,L.pivot i)={L.bornEdge i false,L.bornEdge i true} := by
  ext e
  constructor
  · intro h
    obtain ⟨b,hb⟩ := physical_birth_by_row_has_two_born_resources L i e h
    cases b <;> simp [←hb]
  · intro h
    rcases Finset.mem_insert.mp h with rfl|hr
    · exact physical_born_resource_is_one_of_row_spokes L i false
    · rw [Finset.mem_singleton.mp hr]
      exact physical_born_resource_is_one_of_row_spokes L i true

set_option maxHeartbeats 2400000 in
theorem old_registered_two_edge_focus_is_decoded
    (L : BirthLog m) (M Q : Finset Edge) (ban : Finset Offer)
    (U : OfferType (trimOffers os ban)) (w : List (OfferType (trimOffers os ban)))
    (hN : Q.card=2) (hR : ∀ e∈Q,RegisteredPortWord L ban e (U::w))
    (e : Edge) (he : e∈Q) (heRet : e∈L.asResourceForest.retain M) :
    Q=decodedOldWordHeadFocus (retainedPhysicalBirthRows L M) U.val := by
  classical
  have hFind (a : Edge) (ha : a∈Q) :
      ∃ i b,L.bornEdge i b=a ∧ faceVerts U.val=L.birthVertices i := by
    generalize hw : U::w=w' at *
    cases hR a ha with
    | root => cases hw
    | born i b T hFace _ =>
      have hU := congrArg List.head? hw
      have hUV : U=T := Option.some.inj hU
      exact ⟨i,b,rfl,hUV.symm ▸ hFace⟩
  obtain ⟨i,b,hi,hU⟩ := hFind e he
  have hiR : i∈L.retainedBirths M :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hi.symm ▸ heRet⟩
  have hF : decodedOldWordHeadFocus (retainedPhysicalBirthRows L M) U.val =
      decodedOldBirthRowSpokes (L.label i,L.pivot i) := by
    ext a
    constructor
    · intro ha
      obtain ⟨r,hr,hAr⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨hR,hFace⟩ := Finset.mem_filter.mp hr
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hR
      have hEq : L.birthVertices j=L.birthVertices i := by
        rwa [decoded_old_birth_row_face_matches,hU] at hFace
      rwa [L.birthVertices_injective hEq] at hAr
    · intro ha
      exact Finset.mem_biUnion.mpr ⟨(L.label i,L.pivot i),Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i,hiR,rfl⟩,(decoded_old_birth_row_face_matches L i).trans hU.symm⟩,ha⟩
  rw [hF,decoded_old_birth_row_spokes_matches]
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨j,b',hJ,hV⟩ := hFind a ha
    have hj : j=i := L.birthVertices_injective (hV.symm.trans hU)
    subst j
    cases b' <;> simp [←hJ]
  · rw [hN]
    have hNe : L.bornEdge i false≠L.bornEdge i true := by
      intro h
      have heq : (i,false)=(i,true) := L.birth_code_injective h
      exact Bool.noConfusion (congrArg Prod.snd heq)
    simp [Finset.card_insert_of_not_mem, hNe]

variable {g : Graph} {Root : Type*} {B B' : ℕ}

def decodedHostWordHeadFocus (rows : Finset (ℕ×Edge)) (U : Offer) : Finset (HostEdge g) :=
  Finset.univ.filter (fun e=>e.val∈decodedOldWordHeadFocus rows U)

theorem reset_old_paid_assay_is_fixed_by_decoded_head
    (L : BirthLog m) (M : Finset Edge) (ban assayBan : Finset Offer)
    (c : Call Root g os B) (p : OfferType os) (hP : c.parent=some p)
    (hGone : p.val∈assayBan) (hp : p.val∉ban) (w : List (OfferType (trimOffers os ban)))
    (hN : c.focus.card=2)
    (hReg : ∀ e∈(physicalCall c).focus,
      RegisteredPortWord L ban e (trimmedPresentType ban p hp::w))
    (hRet : ∃ e∈(physicalCall c).focus,e∈L.asResourceForest.retain M) :
    trimPhysicalReset assayBan B' c=rootCall () (decodedHostWordHeadFocus (g:=g)
      (retainedPhysicalBirthRows L M) p.val) := by
  classical
  obtain ⟨e,he,hE⟩ := hRet
  have hC : (physicalCall c).focus.card=2 := by
    change (physicalFocus c.focus).card=2
    rw [physicalFocus,Finset.card_map,hN]
  have hDecode := old_registered_two_edge_focus_is_decoded L M _ ban (trimmedPresentType ban p hp) w
    hC hReg e he hE
  have hFocus : c.focus=decodedHostWordHeadFocus (retainedPhysicalBirthRows L M) p.val := by
    ext a
    rw [←physicalFocus_mem_iff c a]
    change a.val∈(physicalCall c).focus↔a∈decodedHostWordHeadFocus (retainedPhysicalBirthRows L M) p.val
    rw [hDecode]
    simp [decodedHostWordHeadFocus,trimmedPresentType]
  exact trim_reset_equals_fixed_request_of_banned_parent assayBan c p hP hGone _ hFocus

end
end JSP960.TrueFourCycle
