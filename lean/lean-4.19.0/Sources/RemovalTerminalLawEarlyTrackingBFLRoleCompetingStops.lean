module

public import RemovalTerminalLawEarlyTrackingBFLRoleFamilyUniform
public import RemovalTerminalLawEarlyTrackingBFLMomentTimeline
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- Competing guards are paid at their first failure. Each bound only
needs to hold until the other event. A simultaneous failure may be
charged twice; no conditional independence is used. -/
theorem trackingHit_competing_guards (T : Finset Offer) (F : Finset Edge)
    (G P Q : TrackingState→Prop) (n : ℕ) (s : TrackingState) :
    trackingHit T F G (fun z => P z ∨ Q z) n s≤
      trackingHit T F (fun z => G z ∨ Q z) P n s+
        trackingHit T F (fun z => G z ∨ P z) Q n s := by
  induction n generalizing s with
  | zero =>
    rw [trackingHit_zero,trackingHit_zero,trackingHit_zero]
    unfold trackingBit
    by_cases hp : P s <;> by_cases hq : Q s <;> simp [hp,hq]
  | succ n ih =>
    by_cases hp : P s
    · rw [trackingHit_now T F G (fun z => P z ∨ Q z) _ _ (Or.inl hp),
        trackingHit_now T F _ P _ _ hp]
      exact le_add_of_nonneg_right (trackingHit_nonneg T F _ Q _ _)
    by_cases hq : Q s
    · rw [trackingHit_now T F G (fun z => P z ∨ Q z) _ _ (Or.inr hq),
        trackingHit_now T F _ Q _ _ hq]
      exact le_add_of_nonneg_left (trackingHit_nonneg T F _ P _ _)
    by_cases hG : G s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · rw [trackingHit_stop T F G (fun z => P z ∨ Q z) _ _ (by tauto) hG]
      exact add_nonneg (trackingHit_nonneg T F _ P _ _) (trackingHit_nonneg T F _ Q _ _)
    have hG' : ¬G s := fun hh => hG (Or.inl hh)
    have hA : (ordinaryChoices T s.graph F).Nonempty := by tauto
    rw [trackingHit_go T F G (fun z => P z ∨ Q z) _ _ (by tauto) hG' hA,
      trackingHit_go T F _ P _ _ hp (by tauto) hA,
      trackingHit_go T F _ Q _ _ hq (by tauto) hA,←add_div,←Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => ih _) (Nat.cast_nonneg _)

end JSP960.RemovalTerminalLaw
