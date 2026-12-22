module

public import TrueFourCycleIndependentOffFreshEndpointReadEquivalence
public import TrueFourCycleIndependentOffFreshRealLinkArmAtlas
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Two actual ordered ends reconstructed on one canonical atlas
jointly satisfy the fresh-tip geometry. Its only geometric input
left after native admission is the simple reduced physical read. -/
theorem off_fresh_two_real_link_arms_admit_in_one_atlas
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (G : Graph) (T : Finset Offer) (hT : degreeGateTyped S T)
    (complete : ∀ τ,Eligible G τ → τ∈T)
    (d : ℕ) (e : Edge) (p : Option Offer)
    (E : ↥S.roster ≃ ↥(degreeGateDirectRoster T d e p))
    (hE : ∀ t : ↥S.roster, degreeGateOfferAddress S hs t.1 t.2=(E t).1)
    (a x y v z k : ℕ)
    (f g : Edge) (hf : f∈S.graph) (hg : g∈S.graph)
    (A B : DegreeGateWord) (base τ : Offer) (L R : List ℕ)
    (hAnchorF : OffFreshFormalFocus S a x f) (hAnchorG : OffFreshFormalFocus S a y g)
    (hA : degreeGateResourceAddress S hs f hf=A) (hB : degreeGateResourceAddress S hs g hg=B)
    (hL : (x::L).IsChain (offFreshPhysicalLink G (S.φ a)))
    (hR : (y::R).IsChain (offFreshPhysicalLink G (S.φ a)))
    (hLv : L.getLast?.getD x=v) (hRv : R.getLast?.getD y=v) (hRne : R≠[])
    (hNativeL : (A++offFreshReverseWord (S.φ a) (offFreshTotalFace (S.φ a) base) x L,τ)∈
      degreeGateDirectRoster T d e p)
    (hNativeR : (B++offFreshReverseWord (S.φ a) (offFreshTotalFace (S.φ a) base) y R,τ)∈
      degreeGateDirectRoster T d e p) :
    let V := A++offFreshReverseWord (S.φ a) (offFreshTotalFace (S.φ a) base) x L
    let W := B++offFreshReverseWord (S.φ a) (offFreshTotalFace (S.φ a) base) y R
    let t := E.symm ⟨(V,τ),hNativeL⟩
    let u := E.symm ⟨(W,τ),hNativeR⟩
    let O := (S.φ 0,S.φ 1)
    let Left := (degreeGateOrientedWords O V).map Prod.fst
    let Right := (degreeGateOrientedWords O W).map Prod.fst
    let Read := O.1::O.2::(Left++(Right.take (Right.length-1)).drop k)
    V≠W → k≤V.length → k<W.length → (∀ i<k,DegreeGateSharedIndex V W i) →
    Read.Nodup → z∉Read →
    canonicalEdge (S.φ a) v∈τ.edges → degreeGateThird (canonicalEdge (S.φ a) v) τ=z →
    OffFreshAtlasGeometry S hs t.1 u.1 t.2 u.2 := by
  intro V W t u O Left Right Read hDiff hkV hkW hShare hSimple hFresh hRim hTip
  have hLT := off_fresh_real_link_arm_same_atlas S hs G T complete d e p E hE
    a x f hf A base τ L hAnchorF hA hL hNativeL
  have hRT := off_fresh_real_link_arm_same_atlas S hs G T complete d e p E hE
    a y g hg B base τ R hAnchorG hB hR hNativeR
  have hTL : degreeGateOfferAddress S hs t.1 t.2=(V,τ) := by
    rw [hE]
    exact congrArg (fun s : ↥(degreeGateDirectRoster T d e p)=>s.1)
      (E.apply_symm_apply ⟨(V,τ),hNativeL⟩)
  have hTR : degreeGateOfferAddress S hs u.1 u.2=(W,τ) := by
    rw [hE]
    exact congrArg (fun s : ↥(degreeGateDirectRoster T d e p)=>s.1)
      (E.apply_symm_apply ⟨(W,τ),hNativeR⟩)
  have hVL : degreeGateResourceAddress S hs (degreeGateBirthParent t.1) (S.live t.1 t.2).1=V :=
    congrArg Prod.fst hTL
  have hWR : degreeGateResourceAddress S hs (degreeGateBirthParent u.1) (S.live u.1 u.2).1=W :=
    congrArg Prod.fst hTR
  have hFace : S.physical t.1=τ := congrArg Prod.snd hTL
  have hLead := off_fresh_native_atlas_of_actual_reduced_physical_read S hs T hT t.1 u.1 t.2 u.2 a v z k
  dsimp only at hLead hLT hRT
  change OffFreshFormalFocus S a (L.getLast?.getD x) (degreeGateBirthParent t.1) ∧ _ at hLT
  change OffFreshFormalFocus S a (R.getLast?.getD y) (degreeGateBirthParent u.1) ∧ _ at hRT
  rw [hLv] at hLT
  rw [hRv] at hRT
  rw [hVL,hWR,hFace] at hLead
  exact hLead hLT.1 hRT.1 (hRT.2 hRne) hDiff hkV hkW hShare hSimple hFresh hRim hTip

#print axioms off_fresh_two_real_link_arms_admit_in_one_atlas
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
