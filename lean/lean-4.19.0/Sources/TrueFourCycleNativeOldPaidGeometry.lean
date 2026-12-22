module

public import TrueFourCycleNativeOldWordBatch
public import TrueFourCycleNativeActualSeedExpansion
@[expose] public section

/-! The complete geometric data of a paid old row are retained.
The incoming selected clock and its real predecessor are different
roles: the former sets the row horizon, the latter is the omitted
parent. Two different ordinary caller words have disjoint foci. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation InvocationProgram
open JSP960.BookPrivateCavity
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

theorem old_registered_rows_disjoint_of_distinct_words
    (L : BirthLog m) (ban : Finset Offer) {s t : Finset Edge}
    {w v : List (OfferType (trimOffers os ban))}
    (h₁ : ∀ e∈s,RegisteredPortWord L ban e w)
    (h₂ : ∀ e∈t,RegisteredPortWord L ban e v) (h : w≠v) :
    Disjoint s t := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact h ((h₁ e he).unique (h₂ e hf) rfl)

set_option maxHeartbeats 1700000 in
theorem old_registered_retained_row_parent
    (L : BirthLog m) (M : Finset Edge) (ban : Finset Offer)
    (hClean : L.extra=∅)
    (c : Call Root g os B) (hc : supportedFocus c)
    (hHead : c.history.back.head?=c.parent)
    (word : List (OfferType (trimOffers os ban))) {q : Edge}
    (hQ : RegisteredPortWord L ban q word) (hRet : q∈L.asResourceForest.retain M)
    (hSuffix : ordinaryPrivateTail ban c.history.back<:+word)
    (hNon : ordinaryPrivateTail ban c.history.back≠[])
    (hv : ∀ e∈(physicalCall c).focus,RegisteredPortWord L ban e (ordinaryPrivateTail ban c.history.back))
    (hPair : ∃ j,(physicalCall c).focus={L.bornEdge j false,L.bornEdge j true}) :
    ∃ e f : CutEdge g, ∃ p : OfferType os,
      e≠f ∧ c.focus={e,f} ∧ c.parent=some p ∧
      e.val∈faceEdges p.val ∧ f.val∈faceEdges p.val ∧
      faceEdges p.val⊆preplantRetainedPairs L (L.retainedBirths M) := by
  classical
  cases hHistory : c.history.back with
  | nil =>
    simp [ordinaryPrivateTail,hHistory] at hNon
  | cons p ps =>
    have hPa : c.parent=some p := by simpa [hHistory] using hHead.symm
    have hOut : p.val∉ban := by
      intro h
      exact hNon (by simp [ordinaryPrivateTail,hHistory,h])
    have hWord : ordinaryPrivateTail ban c.history.back=
        trimmedPresentType ban p hOut :: ordinaryPrivateTail ban ps := by
      rw [hHistory,ordinaryPrivateTail,dite_eq_right hOut]
    obtain ⟨j,hJ⟩ := hPair
    have hE : L.bornEdge j false∈(physicalCall c).focus := by simp [hJ]
    have hF : L.bornEdge j true∈(physicalCall c).focus := by simp [hJ]
    have hES : L.bornEdge j false∈physicalFocus c.focus := hE
    have hFS : L.bornEdge j true∈physicalFocus c.focus := hF
    obtain ⟨e,he,hE'⟩ := Finset.mem_map.mp hES
    obtain ⟨f,hf,hF'⟩ := Finset.mem_map.mp hFS
    change e.val=L.bornEdge j false at hE'
    change f.val=L.bornEdge j true at hF'
    have hNe : e≠f := by
      intro h
      have hEF : (j,false)=(j,true) :=
        L.birth_code_injective (hE'.symm.trans ((congrArg Subtype.val h).trans hF'))
      exact Bool.noConfusion (congrArg Prod.snd hEF)
    have hFoc : c.focus={e,f} := by
      ext a
      rw [←physicalFocus_mem_iff c a]
      change a.val∈(physicalCall c).focus ↔ _
      rw [hJ,←hE',←hF']
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact ⟨fun h=>h.imp Subtype.ext Subtype.ext,fun h=>h.imp
        (congrArg Subtype.val) (congrArg Subtype.val)⟩
    have hs : ∀ a∈c.focus,a.val∈faceEdges p.val := by simpa [supportedFocus,hPa] using hc
    have hV := hv _ hE
    rw [hWord] at hV hSuffix
    refine ⟨e,f,p,hNe,hFoc,hPa,hs e he,hs f hf,?_⟩
    exact older_registered_parent_is_in_same_preplant L ban M hClean _ q
      (trimmedPresentType ban p hOut) _ _ hV hQ hSuffix hRet

theorem actual_reachable_caller_has_supported_focus
    {xs : CatalogTape Root g os B} {roots : Set (Call Root g os B)}
    (hC : Causal nextCall (roots,∅) xs)
    (hStart : ∀ c∈roots,supportedFocus c) :
    (∀ c o,Action.read c o∈xs→supportedFocus c) ∧
    (∀ c o,Action.invoke c o∈xs→supportedFocus c) :=
  hC.good_callers ⟨hStart,by simp⟩ (fun _ o _ _=>eager_child_supported o.1 o.2)

end
end JSP960.TrueFourCycle

