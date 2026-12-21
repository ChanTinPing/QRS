module

public import TrueFourCycleIndependentOffNativeMinimalDisjointSixSlotAssembler
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy

/-- An actual arm usually has one, two, or three locked intervals.
The switch birth itself and the first new-anchor step are excluded
from both adjacent open intervals. This statement also covers a
length-zero arm and dummy switches at its right boundary. -/
theorem off_native_two_switch_locked_intervals
    (start stop s₁ s₂ j : ℕ) (B : ℕ→Bool)
    (hOrder : start≤s₁ ∧ s₁≤s₂ ∧ s₂≤stop)
    (hBefore : ∀ i,start< i → i<s₁ → B i=true)
    (hMiddle : ∀ i,s₁+1< i → i<s₂ → B i=true)
    (hAfter : ∀ i,s₂+1< i → i<stop → B i=true)
    (hj₁ : start≤j) (hj₂ : j<stop)
    (h0 : j≠start) (h1 : j≠s₁) (h1' : j≠s₁+1)
    (h2 : j≠s₂) (h2' : j≠s₂+1) : B j=true := by
  by_cases ha : j<s₁
  · exact hBefore j (by omega) ha
  by_cases hb : j<s₂
  · exact hMiddle j (by omega) hb
  · exact hAfter j (by omega) hj₂

end JSP960.BookPrivateCavity.SameM.DegreeEnergy
