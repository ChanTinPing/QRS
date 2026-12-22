module

public import TrueFourCycleNativeActualPrivatePortfolio
@[expose] public section

/-! Disjoint literal pins for the entire REQUIRED preplanted link
and its one effective private suffix. Even an unpaid named
seam/pivot and the unpaid private endpoint have a real distinct
logical coordinate. They are not extra draws of the same pin. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

def routedWholeLinkPrivatePins (ban : Finset Offer) (τ : Fin L→OfferType os)
    (e : HostEdge g) (P : List (PrivateMember g (trimOffers os ban) B)) :
    Fin L ⊕ Fin P.length → EffectiveScopedBase g os B ban :=
  Sum.elim (fun j=>.inl (τ j)) (fun j=>.inr (e,P[j].2))

theorem strict_private_stem_lengths_injective
    (ban : Finset Offer) (P : List (PrivateMember g (trimOffers os ban) B)) (e : HostEdge g)
    (h : IsPrivateStemChain e [] P) :
    Function.Injective (fun i : Fin P.length=>(callStem P[i].2.1).length) := by
  intro i j hij
  have hS := private_stem_chain_lengths_pairwise e [] P h
  rw [List.pairwise_iff_getElem] at hS
  rcases lt_trichotomy i.val j.val with hi|hi|hi
  · exact ((ne_of_lt (hS _ _ i.isLt j.isLt hi)) hij).elim
  · exact Fin.ext hi
  · exact ((ne_of_lt (hS _ _ j.isLt i.isLt hi)) hij.symm).elim

theorem actual_whole_link_and_private_word_pins_are_distinct
    (ban : Finset Offer) (τ : Fin L→OfferType os) (hτ : Function.Injective τ)
    (e : HostEdge g) (P : List (PrivateMember g (trimOffers os ban) B))
    (h : IsPrivateStemChain e [] P) :
    Function.Injective (routedWholeLinkPrivatePins ban τ e P) := by
  intro a b hEq
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (hτ (Sum.inl.inj hEq))
    | inr b => cases hEq
  | inr a =>
    cases b with
    | inl b => cases hEq
    | inr b =>
      have he := congrArg Prod.snd (Sum.inr.inj hEq)
      exact congrArg Sum.inr (strict_private_stem_lengths_injective ban P e h
        (congrArg (fun q : Address Unit g (trimOffers os ban) B=>(callStem q.1).length) he))

theorem actual_whole_link_and_private_word_pins_covered
    (ban : Finset Offer) (τ : Fin L→OfferType os)
    (e : HostEdge g) (P : List (PrivateMember g (trimOffers os ban) B)) (h : IsPrivateStemChain e [] P)
    (ter : HostEdge g→List (OfferType (trimOffers os ban))) (hE : ter e=P.map (fun p=>p.2.2)) :
    ∀ j f a,routedWholeLinkPrivatePins ban τ e P j=.inr (f,a) →
      List.IsPrefix (addressGateWord a) (ter f) := by
  intro j f a he
  cases j with
  | inl j => cases he
  | inr j =>
    have hEq : (e,P[j].2)=(f,a) := Sum.inr.inj he
    have hf : e=f := congrArg Prod.fst hEq
    have ha : P[j].2=a := congrArg Prod.snd hEq
    rw [←hf,←ha,hE]
    have hMem : P[j] ∈ P := List.getElem_mem j.isLt
    simpa only [List.nil_append] using private_stem_chain_terminal_prefix e [] P h P[j] hMem

end
end JSP960.TrueFourCycle

