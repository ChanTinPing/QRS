module

public import TrueFourCycleNativeActualInvokedOldSection
public import TrueFourCycleNativeOldPaidGeometry
@[expose] public section

/-! Uniform genuine old-clock density without dropping an old
record's own physical invocation. The old Call depth is fixed
by the owning job; the independent reset uses a separate address cap. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open InvocationProgram JSP960.BookPrivateCavity MeasureTheory Set
open scoped BigOperators ENNReal List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root J Rep A : Type*} [Fintype J] [Fintype Rep] [Fintype A]
variable {g : Graph} {os : List Offer} {B B' : ℕ}

set_option maxHeartbeats 2600000 in
theorem genuine_invoked_old_core_pinned_weight
    (hinit : ∀ T∈os,Eligible g T)
    (seen : Finset ℕ) (seed : Finset Edge) (roots : Set (Call Root g os B))
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban ↔ faceEdges T⊆seed)
    (hBanInternal : ∀ T∈ban,faceEdges T⊆seed)
    (key : A↪(OfferType os×Rep)) (dummy : freeIndices key) (pins : A→ℝ)
    (hPin : ∀ a,(key a).1.val∈ban)
    (pick : J→Offer→Rep) (pin : J→A)
    (r c : J→Call Root g os B) (o : J→Address Root g os B)
    (hPinMap : ∀ j,key (pin j)=((o j).2,pick j (o j).2.val))
    (k : J→ℕ) (cut : J→ℝ)
    (hDepth : ∀ j,(k j+1)+(c j).history.back.length≤B+1)
    (hFocus : ∀ j,(physicalCall (c j)).focus⊆seed)
    (hDisj : ∀ j k,j≠k→Disjoint (physicalCall (c j)).focus (physicalCall (c k)).focus)
    (E : Set (freeIndices key→ℝ))
    (hActual : ∀ z∈E, ∃ full,
      Chronology (actualPresentation Root g os B hinit) seen full ∧
      Causal (actualPresentation Root g os B hinit).next (roots,∅) full ∧
      extraSnapshot (actualPresentation Root g os B hinit) seed seen full=∅ ∧
      ∀ j, Function.Injective (pinnedCorePhysicalPriority key pins pick z j) ∧
        let p := fun a : Address Root g os B=>pinnedCorePhysicalPriority key pins pick z j a.2
        ¬RawReach p catalog nextCall (k j+1) (r j) (cut j) ∧
        ∃ localHead, localHead⊆full ∧
          localHead<+:(timed p catalog nextCall (k j+1) (r j) (cut j)).1 ∧
          Action.invoke (c j) (o j)∈localHead)
    (D : ℝ) (β : ℝ≥0∞)
    (hW : ∀ j,callMass (trimPhysicalReset ban B' (c j)) (k j+1) (pins (pin j))
      ≤β*weightENN D (pins (pin j))) :
    PriorityClockLaw.clockMeasure clockMeasure E ≤
      β^(Fintype.card J) * ∏ j,weightENN D (pins (pin j)) := by
  classical
  refine (genuine_invoked_old_core_pinned_measure (B' := B') hinit seen seed roots
    hCanon hAll hRoots ban hBan hBanInternal key dummy pins hPin pick pin r c o hPinMap k cut hDepth
    hFocus hDisj E hActual).trans ?_
  exact (Finset.prod_le_prod' (fun j _=>hW j)).trans (by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ])

end
end JSP960.TrueFourCycle


