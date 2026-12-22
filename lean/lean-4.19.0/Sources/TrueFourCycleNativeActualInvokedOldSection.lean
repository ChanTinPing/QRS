module

public import TrueFourCycleNativeOldPinnedCorePaid
public import TrueFourCycleNativeNonfinalPortPayment
@[expose] public section

/-! From actual incoming invocation records to the physical
conditional product bound. The selected clock is the pinned
coordinate of that same job and face. The full prefix never needs
to be continued as a clean physical tape. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open InvocationProgram JSP960.BookPrivateCavity MeasureTheory Set
open scoped BigOperators ENNReal List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root J Rep A : Type*} [Fintype J] [Fintype Rep] [Fintype A]
variable {g : Graph} {os : List Offer} {B B' : ℕ}

theorem overwritePinned_at_pinned_coordinate
    {I : Type*} (key : A↪I) (pins : A→ℝ) (z : freeIndices key→ℝ) (a : A) :
    overwritePinned key pins z (key a)=pins a := by
  classical
  have h : key a∈range key := mem_range_self a
  unfold overwritePinned
  rw [dite_eq_left h]
  exact congrArg pins (key.injective (Classical.choose_spec h))

set_option maxHeartbeats 2600000 in
theorem genuine_invoked_old_core_pinned_measure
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
          Action.invoke (c j) (o j)∈localHead) :
    PriorityClockLaw.clockMeasure clockMeasure E ≤
      ∏ j,callMass (trimPhysicalReset ban B' (c j)) (k j+1) (pins (pin j)) := by
  classical
  apply genuine_clean_old_core_section_mass hinit seen seed roots hCanon hAll hRoots
    ban hBan hBanInternal key dummy pins hPin pick c k (pins∘pin) hDepth hFocus hDisj E
  intro z hz
  obtain ⟨full,hCh,hCa,hCl,hAct⟩ := hActual z hz
  refine ⟨full,hCh,hCa,hCl,?_⟩
  intro j
  obtain ⟨hInj,hRaw,localHead,hL,hPref,hI⟩ := hAct j
  let p := fun a : Address Root g os B=>pinnedCorePhysicalPriority key pins pick z j a.2
  obtain ⟨pre,post,hT,hPre⟩ := oldPrefix_membership_extracts_entire_preceding_assay hPref hI
  have hClock : p (o j)=pins (pin j) := by
    change overwritePinned key pins z ((o j).2,pick j (o j).2.val)=_
    rw [←hPinMap j]
    exact overwritePinned_at_pinned_coordinate key pins z (pin j)
  have hPay := actual_timed_positional_captured_prefix p catalog nextCall (k j+1) (r j) (cut j) hRaw hT
  rw [hClock] at hPay
  exact ⟨hInj,fun a ha=>hL (hPre (hPay.2 ha)),hPay.1⟩

end
end JSP960.TrueFourCycle

