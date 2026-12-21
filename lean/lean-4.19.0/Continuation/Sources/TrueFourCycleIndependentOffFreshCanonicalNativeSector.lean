module

public import TrueFourCycleIndependentOffFreshCanonicalUniqueBirthTop
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Canonical geometry for the original finite-cover generator.
An arbitrary edge-birth-unique chart need not have been built by
fresh global top insertions, so it is not used for exhaustion. -/
def OffFreshCanonicalNativeGeometry (T : Finset Offer) (d : ℕ) (base : Offer)
    (z : DegreeGateHostMarkedObject) : Prop :=
  let S := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  degreeGateOrderedState (S.φ 0,S.φ 1)=z.1 ∧
  ∃ (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster),
    t≠u ∧ degreeGateOfferAddress S hs t ht=(z.2.1.1,z.2.2) ∧
    degreeGateOfferAddress S hs u hu=(z.2.1.2,z.2.2) ∧
    OffFreshAtlasGeometry S hs t u ht hu

def offFreshCanonicalNativeSector (N d l r k : ℕ) (G : Graph) (base : Offer) :
    Finset DegreeGateHostMarkedObject :=
  (degreeGateNativeMarkedSector N d l r k G).filter
    (OffFreshCanonicalNativeGeometry (liveProposals (physicalCompleteOffers N) G) d base)

theorem off_fresh_canonical_geometry_has_unique_tops
    (T : Finset Offer) (d a b : ℕ) (base : Offer) :
    OffFreshUniqueBirthTops (degreeGateLayers T (degreeGateCoverStart a b base) d) :=
  off_fresh_unique_birth_tops_layers T _ (off_fresh_unique_birth_tops_start a b base) d

/-- Previously established actual relative coefficients already
apply to this canonical subfamily. Only the new exhaustion/count
uses its stronger construction-specific property. -/
theorem off_fresh_canonical_native_sector_sub (N d l r k : ℕ) (G : Graph) (base : Offer) :
    offFreshCanonicalNativeSector N d l r k G base ⊆ offFreshNativeMarkedSector N d l r k G := by
  intro z hz
  obtain ⟨hRaw,hCanon⟩ := Finset.mem_filter.mp hz
  let T := liveProposals (physicalCompleteOffers N) G
  let S := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  have hT := degree_gate_layers_typed (degreeGateCoverStart z.1.1 z.1.2 base) T
    (by simp [degreeGateTyped,degreeGateCoverStart]) d
  obtain ⟨hRoot,t,u,ht,hu,hDifferent,hLeft,hRight,hGeo⟩ := hCanon
  exact Finset.mem_filter.mpr ⟨hRaw,⟨S,hs,hT,t,u,ht,hu,hDifferent,hRoot,hLeft,hRight,hGeo⟩⟩

#print axioms off_fresh_canonical_geometry_has_unique_tops
#print axioms off_fresh_canonical_native_sector_sub
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
