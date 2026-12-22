module

public import TrueFourCycleNativeEffectiveEntryPort
@[expose] public section

/-! The independent effective continuation has a concrete
globally defined scanner, including on non-induced planted
cores. Root tags persist after the first private entry. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def effectiveActualFirstOwner (o : Address Root g os B) : Option (HostEdge g) := by
  classical
  exact if h : ∃ e : HostEdge g,e∈o.1.focus ∧ e.val∈faceEdges o.2.val then some h.choose else none

theorem effective_first_owner_is_the_true_focus
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (c : Call Root g os B) (hSup : supportedFocus c)
    (T : OfferType os) (hT : (c,T)∈catalog c) :
    ∃ e : HostEdge g,e∈c.focus ∧ e.val∈faceEdges T.val ∧
      effectiveActualFirstOwner (c,T)=some e ∧
      (∀ f∈c.focus,f.val∈faceEdges T.val→f=e) := by
  classical
  obtain ⟨e,he,hU⟩ := true_entry_candidate_has_one_currently_focused_edge hw c hSup T hT
  have h : ∃ f : HostEdge g,f∈c.focus ∧ f.val∈faceEdges T.val := ⟨e,he⟩
  refine ⟨e,he.1,he.2,?_,fun f hf hfT=>hU f ⟨hf,hfT⟩⟩
  unfold effectiveActualFirstOwner
  rw [dite_eq_left h]
  exact congrArg some (hU _ (Classical.choose_spec h))

abbrev RealRoutedEffectiveCall (Root : Type*) (g : Graph) (os : List Offer) (ban : Finset Offer) (B : ℕ) :=
  Call Root g os B ⊕ (HostEdge g×Call Unit g (trimOffers os ban) B)

abbrev RealRoutedEffectiveAddress (Root : Type*) (g : Graph) (os : List Offer) (ban : Finset Offer) (B : ℕ) :=
  Address Root g os B ⊕ (HostEdge g×Address Unit g (trimOffers os ban) B)

def realRoutedCoreAddress (ban : Finset Offer) (o : Address Root g os B) :
    RealRoutedEffectiveAddress Root g os ban B := by
  classical
  exact if h : o.2.val∉ban then
    match effectiveActualFirstOwner o with
    | none => .inl o
    | some e => .inr (e,effectiveEntryAddress ban e o.2 h)
  else .inl o

def realRoutedEffectiveCatalogue (ban : Finset Offer) :
    RealRoutedEffectiveCall Root g os ban B→List (RealRoutedEffectiveAddress Root g os ban B)
  | .inl c => (catalog c).map (realRoutedCoreAddress ban)
  | .inr (e,c) => (catalog c).map (fun o=>.inr (e,o))

def realRoutedEffectiveNext (ban : Finset Offer) :
    RealRoutedEffectiveAddress Root g os ban B→RealRoutedEffectiveCall Root g os ban B
  | .inl o => .inl (nextCall o)
  | .inr (e,o) => .inr (e,nextCall o)

def realRoutedEffectiveKey (ban : Finset Offer) :
    RealRoutedEffectiveAddress Root g os ban B→EffectiveScopedBase g os B ban
  | .inl o => .inl o.2
  | .inr p => .inr p

theorem routed_effective_core_address_matches_clean_induced_key
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (c : Call Root g os B) (hSup : supportedFocus c)
    (hF : (physicalCall c).focus⊆seed)
    (hW : ordinaryPrivateTail ban c.history.back=[])
    (T : OfferType os) (hT : (c,T)∈catalog c) :
    realRoutedEffectiveKey ban (realRoutedCoreAddress ban (c,T))=
      logicalMarkerOf seed ban (c,T) := by
  classical
  by_cases hn : T.val∈ban
  · simp [realRoutedCoreAddress,realRoutedEffectiveKey,logicalMarkerOf,predictableScopedReplayClock,hn]
  · obtain ⟨e,he,hTE,hOwner,_⟩ := effective_first_owner_is_the_true_focus hw c hSup T hT
    have hEd : e.val∈(physicalCall c).focus := (physicalFocus_mem_iff c e).mpr he
    have hN : ¬faceEdges T.val⊆seed := fun h=>hn ((hBan _ (List.mem_toFinset.mp T.property)).mpr h)
    have hHost : faceEdges T.val⊆g.toFinset := fun a ha=>
      List.mem_toFinset.mpr ((eligible_iff_edges.mp (hw _ T.property)) a (mem_faceEdges.mp ha))
    have hFirst : earliestLogicalFace ban (c,T)=T.val := by simp [earliestLogicalFace,hW]
    have hE : logicalSeedPort seed ban (c,T)=some e :=
      logicalSeedPort_unique_when_present hAll ban (c,T) (hFirst.symm ▸ hHost) (hFirst.symm ▸ hN) e
        (hF hEd) (hFirst.symm ▸ hTE)
    have hReq : effectiveEntryAddress (B:=B) ban e T hn=
        logicalPrivateAddress ban e (c,T) hn := by
      unfold effectiveEntryAddress logicalPrivateAddress
      rw [logicalPrivateReroot_at_start _ _ _ hW]
    simp [realRoutedCoreAddress,realRoutedEffectiveKey,logicalMarkerOf,predictableScopedReplayClock,
      hOwner,hE,hn,hReq]

end
end JSP960.TrueFourCycle

