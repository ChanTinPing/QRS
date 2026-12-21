module

public import TrueFourCycleIndependentOffRawOrderedLift
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offNativeSelectedMarkLift
    (N d l r k : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject) (hz : z∈degreeGateNativeMarkedSector N d l r k G) :
    OffNativeOrderedMarkLift (liveProposals (physicalCompleteOffers N) G) d base z :=
  Classical.choice (off_native_raw_ordered_lift N d l r k G base z hz)

def OffNativeOrderedMarkLift.third {T : Finset Offer} {d : ℕ}
    {base : Offer} {z : DegreeGateHostMarkedObject}
    (L : OffNativeOrderedMarkLift T d base z) : ℕ :=
  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  degreeGateThird (degreeGatePaintEdge C.φ (degreeGateBirthParent L.t)) z.2.2

def offNativeSelectedMarkedSector
    (N d l r k cutoff : ℕ) (G : Graph) (base : Offer)
    (z : {z // z∈degreeGateNativeMarkedSector N d l r k G}) : OffSecondSector :=
  let J := offNativeSelectedMarkLift N d l r k G base z.val z.property
  J.sector J.third k cutoff

/-- An exact raw coefficient partition on the original admitted
roster. There is no user-supplied lift, tip, or support data, and
the impossible bin is removed before any probabilistic estimates. -/
theorem off_native_original_second_jet_all_nonempty_bins
    (N d l r k cutoff : ℕ) (G : Graph) (base : Offer) (s a : ℝ) :
    let A := degreeGateNativeMarkedSector N d l r k G
    (∑ z∈A,degreeGateNativeMarkedCoefficient N d G s a z) =
      ∑ j ∈ (Finset.univ.erase OffSecondSector.injectiveDisjoint),
        ∑ z ∈ A.attach.filter (fun z=>offNativeSelectedMarkedSector N d l r k cutoff G base z=j),
          degreeGateNativeMarkedCoefficient N d G s a z.val := by
  intro A
  let K := offNativeSelectedMarkedSector N d l r k cutoff G base
  let w := degreeGateNativeMarkedCoefficient N d G s a
  have h0 : (∑ z∈A.attach.filter (fun z=>K z=.injectiveDisjoint),w z.val)=0 := by
    apply off_native_impossible_sector_zero
    intro x _
    exact off_native_original_lift_no_injective_disjoint _ _ _ _
  calc
    _ = ∑ z ∈ A.attach,w z.val := by
      symm
      exact Finset.sum_attach A w
    _ = ∑ j : OffSecondSector,∑ z∈A.attach.filter (fun z=>K z=j),w z.val :=
      off_second_sector_partition A.attach K (fun z=>w z.val)
    _ = _ := by
      rw [←Finset.sum_erase_add _ _ (Finset.mem_univ OffSecondSector.injectiveDisjoint),h0,add_zero]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
