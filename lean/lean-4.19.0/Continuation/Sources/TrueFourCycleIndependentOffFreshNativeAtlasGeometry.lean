module

public import TrueFourCycleIndependentOffFreshDeepActualHostAllDials
public import TrueFourCycleIndependentOffFreshAtlasIncomparability
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Sole-repeat fresh geometry on the canonical atlas itself.
Every formal endpoint enrolled in this geometry is part of the
positive ancestry of the two literal marked resources. -/
def OffFreshAtlasGeometry (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster) : Prop :=
  let L := degreeGateAncestralBirths S hs (degreeGateBirthParent t) (S.live t ht).1
  let R := degreeGateAncestralBirths S hs (degreeGateBirthParent u) (S.live u hu).1
  let U := degreeGateEdgeVertices (degreeGatePositiveSupport (L.toFinset∪R.toFinset))
  ∃ x b c z : ℕ, x∈U ∧ x≠b ∧ x≠c ∧ OffFreshSolePair S.φ (↑U : Set ℕ) b c ∧
    z∉S.φ '' (↑U : Set ℕ) ∧
    degreeGateBirthParent t=canonicalEdge x b ∧ degreeGateBirthParent u=canonicalEdge x c ∧
    (S.physical t).edges.toFinset={canonicalEdge (S.φ x) (S.φ b),
      canonicalEdge (S.φ x) z,canonicalEdge (S.φ b) z}

/-- A canonical atlas witness supplies both actual positive/off-atom
exclusions and the two marks' incomparability. This is the direct
finite bridge from native geometric membership to signed price. -/
theorem off_fresh_atlas_atom_inputs
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (T : Finset Offer) (hT : degreeGateTyped S T) (d : ℕ)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster)
    (hNe : t≠u) (hType : S.physical t=S.physical u)
    (hFresh : OffFreshAtlasGeometry S hs t u ht hu) :
    let e := degreeGateOrderedState (S.φ 0,S.φ 1)
    let m := degreeGateOfferAddress S hs t ht
    let n := degreeGateOfferAddress S hs u hu
    let G := degreeGateDirectRoster T d e none
    m∈G → n∈G →
    ¬DegreeGateClockCone m n ∧ ¬DegreeGateClockCone n m ∧
      (∀ o∈degreeGatePositiveSelected G m n,o.2≠(S.physical t)) ∧
      (∀ o∈degreeGateMixedOff G e m n,o.2≠(S.physical t)) := by
  intro e m n G hm hn
  dsimp only [OffFreshAtlasGeometry] at hFresh
  obtain ⟨x,b,c,z,hx,hxb,hxc,hRep,hTip,hPL,hQR,hFace⟩ := hFresh
  have ⟨h0,h1,hL,hR⟩ := off_fresh_enrolled_endpoints_from_ancestry S hs t u ht hu
  have hN' : n=(degreeGateResourceAddress S hs (degreeGateBirthParent u) (S.live u hu).1,S.physical t) := by
    unfold n degreeGateOfferAddress
    rw [hType]
  have hInputs := off_fresh_native_chart_atom_clean S hs T hT d (S.physical t)
    _ x b c z hx hxb hxc hTip hRep h0 h1 hFace
    (degreeGateBirthParent t) (degreeGateBirthParent u) (S.live t ht).1 (S.live u hu).1
    hPL hQR hL hR
  have hA : (∀ o∈degreeGatePositiveSelected G m n,o.2≠S.physical t) ∧
      (∀ o∈degreeGateMixedOff G e m n,o.2≠S.physical t) := by
    rw [hN']
    exact hInputs
  have hMN : m≠n := by
    intro he
    exact hNe (degree_gate_offer_address_injective S hs _ _ _ _ he)
  have hi := off_fresh_atom_clean_marks_incomparable T d e none m n (S.physical t)
    hm hn hMN rfl (congrArg Prod.snd hN') hA.1
  exact ⟨hi.1,hi.2,hA.1,hA.2⟩

#print axioms off_fresh_atlas_atom_inputs
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
