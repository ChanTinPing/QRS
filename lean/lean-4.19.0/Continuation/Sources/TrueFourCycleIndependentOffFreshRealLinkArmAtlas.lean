module

public import TrueFourCycleIndependentOffFreshConcreteLinkReadTokens
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- The real read/encode composite yields a formal endpoint that
contains the chosen formal anchor; both arms use the same atlas
equivalence, so equality of the formal anchor is a conclusion. -/
theorem off_fresh_real_link_arm_same_atlas
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (G : Graph) (T : Finset Offer) (complete : ∀ τ,Eligible G τ → τ∈T)
    (d : ℕ) (e : Edge) (p : Option Offer)
    (E : ↥S.roster ≃ ↥(degreeGateDirectRoster T d e p))
    (hE : ∀ t : ↥S.roster, degreeGateOfferAddress S hs t.1 t.2=(E t).1)
    (a x : ℕ) (f : Edge) (hf : f∈S.graph) (A : DegreeGateWord) (base τ : Offer) (Y : List ℕ)
    (hAnchor : OffFreshFormalFocus S a x f)
    (hA : degreeGateResourceAddress S hs f hf=A)
    (hL : (x::Y).IsChain (offFreshPhysicalLink G (S.φ a)))
    (hNative : (A++offFreshReverseWord (S.φ a) (offFreshTotalFace (S.φ a) base) x Y,τ)∈
      degreeGateDirectRoster T d e p) :
    let W := A++offFreshReverseWord (S.φ a) (offFreshTotalFace (S.φ a) base) x Y
    let s := E.symm ⟨(W,τ),hNative⟩
    OffFreshFormalFocus S a (Y.getLast?.getD x) (degreeGateBirthParent s.1) ∧
      (Y≠[] → (degreeGateBirthParent s.1).1=a) := by
  intro W s
  let L := offFreshLinkReads (offFreshTotalFace (S.φ a) base) x Y
  have hCode : offFreshRawAnchoredWord (S.φ a) L=
      offFreshReverseWord (S.φ a) (offFreshTotalFace (S.φ a) base) x Y :=
    off_fresh_link_reads_realise_reverse (S.φ a) x _ Y
  have hRead : offFreshPhysicalAnchoredReads (S.φ a) x L :=
    off_fresh_physical_link_read_tokens G T complete (S.φ a) base Y x hL
  have hP : (A++offFreshRawAnchoredWord (S.φ a) L,τ)∈degreeGateDirectRoster T d e p := by
    rw [hCode]
    exact hNative
  have hStream := off_fresh_anchored_tokens_from_one_native_atlas S hs T d e p E hE
    a L x A τ hRead hP
  obtain ⟨u,hu,hU,hWord,hOrd⟩ :=
    off_fresh_native_anchored_token_stream_lift_ordered S hs a L x f hf A hAnchor hA hStream
  have hToken : degreeGateOfferAddress S hs s.1 s.2=(W,τ) := by
    rw [hE]
    exact congrArg (fun z : ↥(degreeGateDirectRoster T d e p)=>z.1)
      (E.apply_symm_apply ⟨(W,τ),hNative⟩)
  have hLoc : degreeGateResourceAddress S hs (degreeGateBirthParent s.1) (S.live s.1 s.2).1=W :=
    congrArg Prod.fst hToken
  have hEnd := degree_gate_resource_address_injective S hs u (degreeGateBirthParent s.1) hu
    (S.live s.1 s.2).1 ((by simpa only [hCode] using hWord : _=W).trans hLoc.symm)
  change OffFreshFormalFocus S a
    (((offFreshLinkReads (offFreshTotalFace (S.φ a) base) x Y).map Prod.snd).getLast?.getD x) u at hU
  rw [off_fresh_link_reads_realise_tops x (offFreshTotalFace (S.φ a) base) Y] at hU
  refine ⟨hEnd ▸ hU,?_⟩
  intro hY
  have hLne : L≠[] := by
    intro hEmpty
    have hLength := off_fresh_link_reads_realise_tops x (offFreshTotalFace (S.φ a) base) Y
    change L.map Prod.snd=Y at hLength
    rw [hEmpty,List.map_nil] at hLength
    exact hY hLength.symm
  exact hEnd ▸ hOrd hLne

#print axioms off_fresh_real_link_arm_same_atlas
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
