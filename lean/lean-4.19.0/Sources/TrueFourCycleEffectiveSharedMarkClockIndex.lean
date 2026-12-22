module

public import TrueFourCycleEffectiveSharedFactorArmSplit
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

abbrev EffectiveMeetingClock {L : ℕ} (j : Fin L) :=
  Fin j.val ⊕ (Unit ⊕ Fin j.rev.val)

def effectiveMeetingClockToPath {L : ℕ} (j : Fin L) : EffectiveMeetingClock j→Fin L
  | .inl i => ⟨i.val,lt_trans i.isLt j.isLt⟩
  | .inr (.inl _) => j
  | .inr (.inr i) => (⟨i.val,lt_trans i.isLt j.rev.isLt⟩ : Fin L).rev

def effectivePathClockToMeeting {L : ℕ} (j i : Fin L) : EffectiveMeetingClock j :=
  if h : i.val<j.val then .inl ⟨i.val,h⟩
  else if e : i=j then .inr (.inl ())
  else .inr (.inr ⟨i.rev.val,by
    have hn : i.val≠j.val := fun hv=>e (Fin.ext hv)
    rw [Fin.val_rev,Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    omega⟩)

def effectiveMeetingClockEquiv {L : ℕ} (j : Fin L) : EffectiveMeetingClock j ≃ Fin L where
  toFun := effectiveMeetingClockToPath j
  invFun := effectivePathClockToMeeting j
  left_inv i := by
    cases i with
    | inl i => simp [effectiveMeetingClockToPath,effectivePathClockToMeeting,i.isLt]
    | inr i =>
      cases i with
      | inl i =>
        cases i
        simp [effectiveMeetingClockToPath,effectivePathClockToMeeting]
      | inr i =>
        let a : Fin L := ⟨i.val,lt_trans i.isLt j.rev.isLt⟩
        have h : ¬a.rev.val<j.val := by
          rw [Fin.val_rev]
          have hi := i.isLt
          have hrev := Fin.val_rev j
          dsimp [a]
          omega
        have he : a.rev≠j := by
          intro h'
          have h'' := congrArg Fin.rev h'
          rw [Fin.rev_rev] at h''
          have hh := congrArg Fin.val h''
          change i.val=j.rev.val at hh
          exact i.isLt.ne hh
        change effectivePathClockToMeeting j a.rev=.inr (.inr i)
        simp only [effectivePathClockToMeeting,dite_eq_right h,dite_eq_right he,Fin.rev_rev]
        rfl
  right_inv i := by
    unfold effectivePathClockToMeeting
    split
    · rfl
    · split
      · simp_all [effectiveMeetingClockToPath]
      · change i.rev.rev=i
        exact Fin.rev_rev i

theorem effective_meeting_clock_left_val {L : ℕ} (j : Fin L) (i : Fin j.val) :
    (effectiveMeetingClockEquiv j (.inl i)).val=i.val := rfl

theorem effective_meeting_clock_middle {L : ℕ} (j : Fin L) :
    effectiveMeetingClockEquiv j (.inr (.inl ()))=j := rfl

theorem effective_meeting_clock_right_rev {L : ℕ} (j : Fin L) (i : Fin j.rev.val) :
    ((effectiveMeetingClockEquiv j (.inr (.inr i))).rev).val=i.val := by
  change ((⟨i.val,lt_trans i.isLt j.rev.isLt⟩ : Fin L).rev.rev).val=i.val
  rw [Fin.rev_rev]

#print axioms effectiveMeetingClockEquiv
end
end JSP960.TrueFourCycle
