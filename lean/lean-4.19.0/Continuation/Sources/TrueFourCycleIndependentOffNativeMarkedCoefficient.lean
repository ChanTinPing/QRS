module

public import TrueFourCycleIndependentOffNativeNested
public import TrueFourCycleIndependentOffFreshActualLongSignedFromCells
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

/-- A witness to the original typed cover address; both marked
candidate occurrences have the same actual clock type. -/
structure OffNativeOrderedMarkLift (T : Finset Offer) (d : ℕ)
    (base : Offer) (z : DegreeGateHostMarkedObject) where
  t : Offer
  u : Offer
  ht : t∈(degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d).roster
  hu : u∈(degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d).roster
  distinct : t≠u
  addrLeft :
    degreeGateOfferAddress
      (degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d)
      (degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d) t ht =
      (z.2.1.1,z.2.2)
  addrRight :
    degreeGateOfferAddress
      (degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d)
      (degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d) u hu =
      (z.2.1.2,z.2.2)

def OffNativeOrderedMarkLift.sector {T : Finset Offer} {d : ℕ} {base : Offer}
    {z : DegreeGateHostMarkedObject} (J : OffNativeOrderedMarkLift T d base z)
    (tip k cutoff : ℕ) : OffSecondSector :=
  offOriginalMarkedSector _ (degree_gate_tree_layers T _
    (degree_gate_tree_start z.1.1 z.1.2 base) d) J.t J.u J.ht J.hu tip k cutoff

/-- Ordered second-jet coefficients are kept literally. The subtyping
only changes the summation roster, not signs, time weight, or mark order. -/
theorem off_native_ordered_second_jet_partition
    (N d l r k cutoff : ℕ) (T : Finset Offer) (G : Graph) (base : Offer)
    (time dial : ℝ)
    (tip : DegreeGateHostMarkedObject → ℕ)
    (lift : ∀ z, z∈degreeGateNativeMarkedSector N d l r k G →
      OffNativeOrderedMarkLift T d base z) :
    let A := degreeGateNativeMarkedSector N d l r k G
    (∑ z∈A, degreeGateNativeMarkedCoefficient N d G time dial z) =
      ∑ j : OffSecondSector, ∑ z ∈ A.attach.filter
        (fun z => (lift z.val z.property).sector (tip z.val) k cutoff=j),
        degreeGateNativeMarkedCoefficient N d G time dial z.val := by
  intro A
  calc
    _ = ∑ z ∈ A.attach,degreeGateNativeMarkedCoefficient N d G time dial z.val := by
      symm
      exact Finset.sum_attach A (degreeGateNativeMarkedCoefficient N d G time dial)
    _ = _ := off_second_sector_partition A.attach
      (fun z => (lift z.val z.property).sector (tip z.val) k cutoff)
      (fun z => degreeGateNativeMarkedCoefficient N d G time dial z.val)

/-- The previously verified atlas data determine an actual ordered
mark lift for every canonical fresh member; no new selection from an
a priori larger raw-word family is required on this sector. -/
theorem off_native_ordered_lift_of_fresh_canonical
    (T : Finset Offer) (d : ℕ) (base : Offer) (z : DegreeGateHostMarkedObject)
    (hz : OffFreshCanonicalNativeGeometry T d base z) :
    Nonempty (OffNativeOrderedMarkLift T d base z) := by
  obtain ⟨_,t,u,ht,hu,hne,hL,hR,_⟩ := hz
  exact ⟨⟨t,u,ht,hu,hne,hL,hR⟩⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
