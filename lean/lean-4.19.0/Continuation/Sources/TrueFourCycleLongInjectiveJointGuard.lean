module

public import TrueFourCycleLongInjectiveDegreeActual
public import RemovalTerminalLawEarlyTrackingBFLMomentTimeline
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity
open scoped Topology
noncomputable section

/-- Remove the intermediate stops by paying the first sharpened stripe
exit once. Both degree and shape use the very same accepted trajectory. -/
theorem eventually_longInjective_joint_guard_tail (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,
      trackingHit (physicalCompleteOffers n) ∅ (fun z => sharedBFLH n≤z.index)
        (fun z => longInjectiveDegreeBad n z ∨ ¬longInjectiveStripe n z)
        (sharedBFLH n) (physicalCompleteTrackingState n) ≤ 3*(n:ℝ)^(-q) := by
  filter_upwards [eventually_longInjective_true_stripe_tail q hq,
    eventually_longInjective_actual_degrees q] with n hS hD
  let T := physicalCompleteOffers n
  let H := sharedBFLH n
  let s := physicalCompleteTrackingState n
  let S (z : TrackingState) := H≤z.index
  let Q (z : TrackingState) := ¬longInjectiveStripe n z
  let P := longInjectiveDegreeBad n
  have hD' : trackingHit T ∅ Q P H s≤2*(n:ℝ)^(-q) := by
    rw [←physicalComplete_trackingHit_add_sound_stop Q P H s
      (physicalCompleteStateOK_start n)]
    simpa only [longInjectiveDegreeStop,or_comm] using! hD
  have hEq : trackingHit T ∅ Q P H s=trackingHit T ∅ (fun z=>S z ∨ Q z) P H s := by
    have HJ := trackingHit_accepted_cutoff T ∅ Q P H (fun _ hz=>hz.1) H H s le_rfl (by omega)
    simpa only [S,or_comm] using HJ
  refine (trackingHit_or_split_new_guard T ∅ S P Q H s).trans ?_
  rw [←hEq]
  exact (add_le_add hD' hS).trans_eq (by ring)

end
end JSP960.TrueFourCycle
