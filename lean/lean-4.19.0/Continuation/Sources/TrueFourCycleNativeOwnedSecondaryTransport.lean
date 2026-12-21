module

public import TrueFourCycleNativeOwnedPartitionIntegral
public import TrueFourCycleNativeOwnedTrueReadout
public import TrueFourCycleNativeSixStageSwap
@[expose] public section

/-! Move the opposite spoke into slot 1 after the physical owner
has already been selected in the fixed chronology. No claim about
the identity of birth extras under permuting the six sweeps. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

theorem literal_native_mark_secondary_swap
    (hi : ∀ U∈os,Eligible g U)
    (phys : OfferType os≃Fin m) (p : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ) :
    literalNativeRawSixMark phys p q r t x=
      literalNativeRawSixMark phys p q (r∘swapSecondaryRoot) (t∘swapSecondaryRoot) x := by
  rw [literal_native_raw_mark_eq_capped_brace hi,literal_native_raw_mark_eq_capped_brace hi]
  have h0 : swapSecondaryRoot 0=0 := by decide
  have h1 : swapSecondaryRoot 1=2 := by decide
  have h2 : swapSecondaryRoot 2=1 := by decide
  simpa only [Function.comp_apply,h0,h1,h2] using
    signed_brace_secondary_swap (phys p)
      (braceScanRoot (actualPresentation Root g os B hi) phys.symm q (r 0) (t 0))
      (braceScanRoot (actualPresentation Root g os B hi) phys.symm q (r 1) (t 1))
      (braceScanRoot (actualPresentation Root g os B hi) phys.symm q (r 2) (t 2))
      (braceTape phys.symm (nativeFin2Tape x))

set_option maxHeartbeats 16000000 in
theorem native_owned_cell_secondary_swap
    (hi : ∀ U∈os,Eligible g U) (T : Offer) (first : Edge) (C : OwnedMarkedCore)
    (phys : OfferType os≃Fin m) (p : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ)
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hFoc : ∀ j,coversFocus (faceVerts T) (physicalCall (r j)).focus) :
    nativeOwnedCellRawScore hi T first C phys p q r t x=
      nativeOwnedCellRawScore hi T first C phys p q (r∘swapSecondaryRoot) (t∘swapSecondaryRoot) x := by
  classical
  let P := actualPresentation Root g os B hi
  let X := mixedTrace P q (List.ofFn (trueRawSixJob phys p r t x))
  let Y := mixedTrace P q (List.ofFn (trueRawSixJob phys p (r∘swapSecondaryRoot) (t∘swapSecondaryRoot) x))
  have hSec (i : Fin 3) : coversFocus (faceVerts T) (physicalCall ((r∘swapSecondaryRoot) i)).focus :=
    hFoc (swapSecondaryRoot i)
  rw [native_owned_cell_raw_score_eq_original_cell hi T first C phys p q r t x hHost hCanon hFoc,
    native_owned_cell_raw_score_eq_original_cell hi T first C phys p q _ _ x hHost hCanon hSec,
    ←literal_native_mark_secondary_swap hi phys p q r t x]
  change signedEventCut (C.owns T first P X) _=signedEventCut (C.owns T first P Y) _
  have hYX : Y⊆X := fun e he=> (raw_six_job_secondary_swap_same_actions P phys p r t x q e).mp he
  have hXY : X⊆Y := fun e he=> (raw_six_job_secondary_swap_same_actions P phys p r t x q e).mpr he
  by_cases hV : C.valid T g first
  · let S := C.support T
    let seed := within S g.toFinset
    have hChX : Chronology P S X := by
      apply mixedTrace_chronology P q _ S
      intro J hJ
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hJ
      exact (hFoc (sixSelectorRoot j)).mono (OwnedMarkedCore.seed_subset hV)
    have hChY : Chronology P S Y := by
      apply mixedTrace_chronology P q _ S
      intro J hJ
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hJ
      exact (hSec (sixSelectorRoot j)).mono (OwnedMarkedCore.seed_subset hV)
    have hC := actual_core_clean_iff_of_same_actions P hHost hChX hChY hCanon
      (show seed⊆within S g.toFinset from Finset.Subset.refl _) hXY hYX
    have hAdv := actual_advance_eq_of_same_actions P (faceVerts T) hXY hYX
    have hOwn : C.owns T first P X↔C.owns T first P Y := by
      unfold OwnedMarkedCore.owns
      change (_∧S⊆advance P (faceVerts T) X∧extraSnapshot P seed S X=∅)↔
        (_∧S⊆advance P (faceVerts T) Y∧extraSnapshot P seed S Y=∅)
      rw [hAdv,hC]
    rw [propext hOwn]
  · have hX : ¬C.owns T first P X := fun h=>hV h.1
    have hY : ¬C.owns T first P Y := fun h=>hV h.1
    rw [signedEventCut_false hX,signedEventCut_false hY]

end
end JSP960.TrueFourCycle
