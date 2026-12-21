module

public import RemovalTerminalLawEarlyTrackingBFLRoleQCalibrate
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

/-- A two-sided fixed-horizon deviation is bounded by the two actual
signed crossing probabilities, without changing the common stopping
rule or conditioning on the outcome. -/
theorem bflRole_Q_absolute_from_signed
    (T : Finset Offer) (stop : TrackingState→Prop)
    (S : TrackingState→ℝ) (C A R : ℝ) (n : ℕ) (s : TrackingState)
    (hP : trackingHit T ∅ stop (fun z => z.index≤n ∧ A+C≤S z) n s≤R)
    (hN : trackingHit T ∅ stop (fun z => z.index≤n ∧ A-C≤ -S z) n s≤R) :
    trackingHit T ∅ stop (fun z => z.index≤n ∧ A≤|S z-C|) n s≤2*R := by
  let P (z : TrackingState) := z.index≤n ∧ A+C≤S z
  let Q (z : TrackingState) := z.index≤n ∧ A-C≤ -S z
  have hSub : ∀ z, z.index≤n ∧ A≤|S z-C| → P z ∨ Q z := by
    intro z hz
    by_cases h : 0≤S z-C
    · left
      rw [abs_of_nonneg h] at hz
      exact ⟨hz.1,by linarith only [hz.2]⟩
    · right
      rw [abs_of_nonpos (le_of_not_ge h)] at hz
      exact ⟨hz.1,by linarith only [hz.2]⟩
  refine (trackingHit_mono T ∅ stop _ _ hSub n s).trans ?_
  refine (trackingHit_or T ∅ stop P Q n s).trans ?_
  rw [two_mul]
  exact add_le_add hP hN

end JSP960.RemovalTerminalLaw
