module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldStoppedFold
public import TrueFourCycleIndependentOffShortSoleAliasRimPaintNodup
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- For an equal-exit return with the right arm empty, drop the
terminal LEFT copy, not the inherited starting label. This is the
case in which erasing the right terminal everywhere is incorrect. -/
theorem off_short_old_equal_exit_empty_right_erase_left
    (s : ℕ) (L : List ℕ) :
    (offShortAliasJoinedRim (s::L) [s]).dropLast=(s::L).dropLast := by
  simp [offShortAliasJoinedRim]

/-- A single bad pair on the full enrolled support cannot have
three distinct formal preimages. This rules out a terminal meeting
at a surviving start when *both* local arms are nonempty. -/
theorem off_short_old_full_defect_no_third_copy
    (U : Finset ℕ) (paint : ℕ→ℕ) (b c s : ℕ)
    (hb : b∈U) (hc : c∈U) (hs : s∈U)
    (hbc : b≠c) (hsc : s≠c) (hsb : s≠b)
    (hMeet : paint b=paint c) (hStart : paint s=paint b)
    (hDefect : U.card-(U.image paint).card=1) : False := by
  have hi := off_short_single_defect_erase_inj U paint b c hb hc hbc hMeet hDefect
  exact hsb (hi (Finset.mem_erase.mpr ⟨hsc,hs⟩)
    (Finset.mem_erase.mpr ⟨hbc,hb⟩) hStart)

/-- The admitted two-single return cannot share its first real
post-σ offer. Use the original word cut, not a cut on a synthetic
list with the exit direction removed. -/
theorem off_short_old_equal_exit_two_single_forbidden
    (x s y : ℕ) (σ τ υ : Offer) (e f j : Edge)
    (hL : OffShortAliasRimTrace x s [y] [(τ,e)])
    (hR : OffShortAliasRimTrace x s [y] [(υ,f)])
    (hCut : ¬DegreeGateSharedIndex [(σ,j),(τ,e)] [(σ,j),(υ,f)] 1) :
    False := by
  have hEq := off_short_alias_same_exit_two_single_readout x s y τ υ e f hL hR
  rcases Prod.mk.inj hEq with ⟨rfl,rfl⟩
  exact hCut ⟨by simp,by simp,rfl⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
