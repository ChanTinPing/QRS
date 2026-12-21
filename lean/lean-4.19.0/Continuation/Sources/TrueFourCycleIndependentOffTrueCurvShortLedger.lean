module

public import TrueFourCycleIndependentOffActualRosterEndpoint
public import BookPrivateCavitySameMStaticTrueDegreeGateHostDeepRoot
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

structure OffActualShortCut (N d : ℕ) (G : Graph)
    (z : DegreeGateHostMarkedObject) where
  leftDepth : ℕ
  rightDepth : ℕ
  commonDepth : ℕ
  admits : z ∈ degreeGateNativeMarkedSector N d leftDepth rightDepth commonDepth G

def off_actual_short_cut
    (N d J : ℕ) (G : Graph) (e : Edge) (t : Offer)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (z : DegreeGateHostMarkedObject) (hz : z∈degreeGatePhysicalShortMarkObjects N d J G e t) :
    OffActualShortCut N d G z := by
  apply Classical.choice
  obtain ⟨m,_,k,_,l,_,ha⟩ := degree_gate_short_mark_object_member_sector N d J G e t he z hz
  exact ⟨⟨k+l,m-l,k,ha⟩⟩

def offActualCurvShortSector
    (N d J cutoff : ℕ) (G : Graph) (e : Edge) (t base : Offer)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (z : ↥(degreeGatePhysicalShortMarkObjects N d J G e t)) : OffSecondSector :=
  let D := off_actual_short_cut N d J G e t he z.val z.property
  let L := offNativeSelectedMarkLift N d D.leftDepth D.rightDepth D.commonDepth
    G base z.val D.admits
  L.sector L.third D.commonDepth cutoff

/-- One orientation from the original marked derivative list,
with its literal prefactor 2. No replacement by both raw
orientations and no use of a nonnegative biUnion inequality. -/
theorem off_native_true_short_curvature_sector_ledger
    (N d J cutoff : ℕ) (G : Graph) (e : Edge) (t base : Offer) (s a : ℝ)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)) :
    let A := degreeGatePhysicalShortMarkObjects N d J G e t
    degreeGateNativeCurvShort N d J G e t s a =
      2*(∑ j∈Finset.univ.erase OffSecondSector.injectiveDisjoint,
         ∑ z∈A.attach.filter (fun z=>offActualCurvShortSector N d J cutoff G e t base he z=j),
         degreeGateNativeMarkedCoefficient N d G s a z.val) := by
  intro A
  let K := offActualCurvShortSector N d J cutoff G e t base he
  let w := degreeGateNativeMarkedCoefficient N d G s a
  have hz : (∑ z∈A.attach.filter (fun z=>K z=.injectiveDisjoint),w z.val)=0 := by
    apply off_native_impossible_sector_zero
    intro z _
    exact off_native_original_lift_no_injective_disjoint _ _ _ _
  unfold degreeGateNativeCurvShort
  congr 1
  calc
    (∑ z∈A,w z) = ∑ z∈A.attach,w z.val := (Finset.sum_attach A w).symm
    _ = ∑ j : OffSecondSector,∑ z∈A.attach.filter (fun z=>K z=j),w z.val :=
      off_second_sector_partition A.attach K (fun z=>w z.val)
    _ = _ := by rw [←Finset.sum_erase_add _ _ (Finset.mem_univ OffSecondSector.injectiveDisjoint),hz,add_zero]

/-- Original exact dial curvature: signed short bins and the two
separately priced tails, with the original gate-type grouping. -/
theorem off_native_actual_curvature_partition
    (N d q J cutoff : ℕ) (G : Graph) (e : Edge) (t base : Offer) (s a : ℝ)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (hDepth : q+J+1≤d) :
    let A := degreeGatePhysicalShortMarkObjects N d J G e t
    degreeGateDirectCurv (liveProposals (physicalCompleteOffers N) G) d e none s t a =
      2*(∑ j∈Finset.univ.erase OffSecondSector.injectiveDisjoint,
         ∑ z∈A.attach.filter (fun z=>offActualCurvShortSector N d J cutoff G e t base he z=j),
         degreeGateNativeMarkedCoefficient N d G s a z.val) +
        degreeGateNativeCurvMiddle N d q J G e t s a +
        degreeGateNativeCurvDeep N d q G e t s a := by
  intro A
  rw [degree_gate_native_curv_three_sectors N d q J G e t s a hDepth]
  rw [off_native_true_short_curvature_sector_ledger N d J cutoff G e t base s a he]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
