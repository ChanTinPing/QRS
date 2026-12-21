module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldDecodedMoment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- The original shared-anchor decoder erased the start membership
witness, but its genuine formal arm implies it. This also works in
the zero-length arm because its endpoint is the same resource. -/
theorem off_short_old_atlas_arm_start_mem
    (C : DegreeGateCoverChart) (s f : Edge) (W : List (Offer×Edge))
    (hW : OffShortAtlasArm C s W f) (hf : f∈C.graph) : s∈C.graph := by
  cases hW with
  | empty => exact hf
  | step ht hChild hTail => exact (C.live _ ht).1

/-- Actual start has exactly the announced first shared offer and
its own exit direction. Recover this from literal appended
addresses by cancelling the ordered painted suffix. -/
theorem off_short_old_atlas_arm_first_address
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s f : Edge) (W : List (Offer×Edge))
    (hW : OffShortAtlasArm C s W f) (hf : f∈C.graph) (σ : Offer) (j : Edge)
    (hEnd : degreeGateResourceAddress C hs f hf=(σ,j)::offShortAtlasPaintArm C W) :
    degreeGateResourceAddress C hs s (off_short_old_atlas_arm_start_mem C s f W hW hf)=[(σ,j)] := by
  have hA := off_short_actual_atlas_arm_address C hs s f W hW
    (off_short_old_atlas_arm_start_mem C s f W hW hf) hf
  rw [hEnd] at hA
  exact (List.append_cancel_right
    (show [(σ,j)]++offShortAtlasPaintArm C W =
      degreeGateResourceAddress C hs s (off_short_old_atlas_arm_start_mem C s f W hW hf)++
      offShortAtlasPaintArm C W from hA)).symm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
