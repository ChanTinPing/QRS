module

public import TrueFourCycleIndependentOffShortTrueCutGlue
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

/-- Actual one-host union comparison at the graft boundary. Once
forward/reverse chart reads identify the physical footprint, zero
canonical deficit is exactly the no-old-label test, even when
the earlier trunk is arbitrarily long. -/
theorem off_short_graft_zero_deficit_iff {G : Graph} {T : Finset Offer}
    (U : Finset ℕ) (φ : ℕ→ℕ)
    (B : List (OffFreshBackwardMove G T)) (s : OffFreshBackwardState G)
    (hRead : U.image φ=s.2 ∪ (offNativeBackwardNewLabels s B).toFinset)
    (hFormal : U.card=s.2.card+B.length) :
    U.card-(U.image φ).card=0 ↔ ∀ i,¬offFreshActualBadLabelAt s B i := by
  have hLe : (U.image φ).card≤U.card := Finset.card_image_le
  rw [←off_native_backward_compatibility_card B s,←hRead,←hFormal]
  omega

end
end JSP960.TrueFourCycle
