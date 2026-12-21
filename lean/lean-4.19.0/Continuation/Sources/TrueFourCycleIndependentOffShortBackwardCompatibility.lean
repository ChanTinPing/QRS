module

public import TrueFourCycleIndependentOffShortRawPairSplit
public import TrueFourCycleIndependentOffBirthRepeats
public import TrueFourCycleFreshShortBackwardsParentReentry
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

def offNativeBackwardNewLabels {G : Graph} {T : Finset Offer} :
    OffFreshBackwardState G → List (OffFreshBackwardMove G T) → List ℕ
  | _,[]=>[]
  | s,b::L=>degreeGateThird s.1.val b.1.val ::
      offNativeBackwardNewLabels (offFreshShortBackwardEnroll s b) L

theorem off_native_backward_new_label_length {G : Graph} {T : Finset Offer}
    (L : List (OffFreshBackwardMove G T)) :
    ∀ s, (offNativeBackwardNewLabels s L).length=L.length := by
  induction L with
  | nil => intro s; rfl
  | cons b L ih =>
    intro s
    simp [offNativeBackwardNewLabels,ih]

/-- The bad-word test is exactly chronological label repetition when
the entire local support is the initial seen set. No additional
root orientation condition enters the payment. -/
theorem off_native_backward_zero_repeats_iff {G : Graph} {T : Finset Offer}
    (L : List (OffFreshBackwardMove G T)) :
    ∀ s, offBirthRepeats s.2 (offNativeBackwardNewLabels s L)=0 ↔
      ∀ j,¬offFreshActualBadLabelAt s L j := by
  induction L with
  | nil => intro s; simp [offBirthRepeats,offNativeBackwardNewLabels,offFreshActualBadLabelAt]
  | cons b L ih =>
    intro s
    let z := degreeGateThird s.1.val b.1.val
    let t := offFreshShortBackwardEnroll s b
    letI : DecidableEq ℕ := Classical.decEq _
    have hSeen : insert z s.2 = t.2 := by
      ext a
      simp [t, z, offFreshShortBackwardEnroll]
    simp only [offNativeBackwardNewLabels, offBirthRepeats]
    rw [hSeen]
    change (if z∈s.2 then 1 else 0) +
      offBirthRepeats t.2 (offNativeBackwardNewLabels t L)=0 ↔
      ∀ j,¬offFreshActualBadLabelAt s (b::L) j
    rw [Nat.add_eq_zero_iff,(ih t)]
    constructor
    · rintro ⟨h0,h1⟩ j
      cases j with
      | zero =>
        change z∉s.2
        intro hz
        simp [hz] at h0
      | succ j => exact h1 j
    · intro h0
      have hz : z∉s.2 := h0 0
      exact ⟨by simp [hz],fun j=>h0 (j+1)⟩

theorem off_native_backward_compatibility_card {G : Graph} {T : Finset Offer}
    (L : List (OffFreshBackwardMove G T)) (s : OffFreshBackwardState G) :
    (s.2 ∪ (offNativeBackwardNewLabels s L).toFinset).card=s.2.card+L.length ↔
      ∀ j,¬offFreshActualBadLabelAt s L j := by
  rw [←off_native_backward_zero_repeats_iff L s]
  let N := offNativeBackwardNewLabels s L
  let U := s.2 ∪ N.toFinset
  change U.card = s.2.card + L.length ↔ _
  letI : DecidableEq ℕ := Classical.decEq _
  have hU : s.2 ∪ N.toFinset = U := by
    ext a
    simp [U]
  have h := off_birth_repeats_exact N s.2
  change offBirthRepeats s.2 N + (s.2 ∪ N.toFinset).card = s.2.card + N.length at h
  rw [hU, show N.length = L.length from off_native_backward_new_label_length L s] at h
  change offBirthRepeats s.2 N + U.card = s.2.card + L.length at h
  change U.card = s.2.card + L.length ↔ offBirthRepeats s.2 N = 0
  constructor
  · intro hc
    exact Nat.add_right_cancel (h.trans (hc.symm.trans (Nat.zero_add _).symm))
  · intro hr
    simpa only [hr, Nat.zero_add] using h

end
end JSP960.TrueFourCycle
