module

public import TrueFourCycleNonincidentActualCarrier
public import TrueFourCycleNonincidentMaskedBannedUpper
public import TrueFourCycleNativeTerminalHighFixed
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

/-- The physical suffix uses exactly the same pair of target/partner
resources and fixed full horizon 2 as the known high-expense theorem. -/
def NativeNonincidentCase.overflowConfig
    {I : Type*} {off : I} {z : Offer} {g : Graph} {seed : Finset Edge} {y n : ℕ}
    (K : NativeNonincidentCase I off z g seed y n) (B k : ℕ) (hk : k≤B+1)
    (D eta : ℝ) (hPrice : BannedPrivateUpper g K.os B k D eta (2+2*(19*40))) :
    ActualFourOverflowHost Unit g K.os B k n K.e.val K.f.val (terminalSeen K.e K.f) D eta where
  init := K.init
  pivot := (K.label K.pivot).val
  a := nativeTerminalRoot B K.e
  b := nativeTerminalRoot B K.f
  t := 2
  aFocus := nativeTerminalRoot_focus B K.e
  bFocus := nativeTerminalRoot_focus B K.f
  aParent := rfl
  bParent := rfl
  aDepth := by simpa [nativeTerminalRoot,rootCall,History.empty] using hk
  bDepth := by simpa [nativeTerminalRoot,rootCall,History.empty] using hk
  canonical := K.canonical
  seedInside := terminal_seed_is_inside K.e K.f
  goodPair := K.partner
  bound := K.labelBound
  localPrice := hPrice

theorem actual_nonincident_high_is_real_native_overflow
    {I : Type*} {off : I} {z : Offer} {g : Graph} {seed : Finset Edge} {y n : ℕ}
    (K : NativeNonincidentCase I off z g seed y n) (B k : ℕ) (hk : k≤B+1)
    (D eta : ℝ) (hPrice : BannedPrivateUpper g K.os B k D eta (2+2*(19*40)))
    (r : OfferType K.os×Bool→ℝ)
    (hGate : nativeTerminalClockGate k r)
    (hOver : 40≤nativeTerminalFourExtra K.init K.label K.pivot B k K.e K.f r) :
    actualFourOverflow (K.overflowConfig B k hk D eta hPrice) (nativeFin2Tape r) := by
  obtain ⟨hInj,_hUnit,hRaw⟩ := hGate
  exact ⟨nativeFin2Tape_injective r hInj,hRaw,hOver⟩

end
end JSP960.TrueFourCycle
