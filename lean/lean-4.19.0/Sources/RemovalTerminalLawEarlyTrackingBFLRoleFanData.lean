module

public import RemovalTerminalLawEarlyTrackingBFLRoleSidePinnedChart
public import RemovalTerminalLawEarlyTrackingBFLRoleWeights
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity

theorem bflRole_non_escape_step_older
    (s t : LadderState) (hs : LadderGood s) (c : LadderLetter)
    (hc : c≠.escape) (h : ladderStep s c=some t) :
    t.last=s.last+1 ∧ ∃ b,b<t.last-1 ∧ t.other=some b := by
  have hLast := (ladderStep_good_count _ _ _ hs h).2.1
  refine ⟨hLast,?_⟩
  cases c with
  | escape => exact (hc rfl).elim
  | one =>
    have ht : t=ladderAppend s (some (s.last-1)) := (Option.some.inj h).symm
    have hL := hs.1
    exact ⟨s.last-1,by omega,by rw [ht]; rfl⟩
  | zero =>
    change (if 3≤s.last then s.other.map (fun x => ladderAppend s (some x)) else none)=some t at h
    split at h
    · cases hS : s.other with
      | none => simp [hS] at h
      | some b =>
        have ht : t=ladderAppend s (some b) := (Option.some.inj (by simpa [hS] using h)).symm
        have HB := hs.2.2 b (by simp [hS])
        exact ⟨b,by omega,by rw [ht]; rfl⟩
    · simp at h

theorem bflRole_bound_weight_arithmetic (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (hW : BFLBoundedWord M w) :
    w.length+1+(M-1)*escapeCount w≤3*M := by
  rcases hW.2.2 with ⟨h,L⟩|⟨h,L,_⟩|⟨h,L,_⟩ <;> rw [h] <;>
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_succ] <;> omega

theorem bflRole_fan_proxy_weight (M : ℕ) (hM : 3≤M) (w v : List LadderLetter)
    (hW : BFLBoundedWord M w) (hL : M≤w.length)
    (hP : (v++[LadderLetter.one]).length=w.length-M+2)
    (hC : escapeCount (v++[LadderLetter.one])=escapeCount w+1) :
    3*bflSignedWeight M (v++[LadderLetter.one]).length
       (escapeCount (v++[LadderLetter.one]))=bflSignedWeight M w.length (escapeCount w) := by
  rw [hP,hC]
  exact bflSignedWeight_side M w.length (escapeCount w) (by omega) hL
    (bflRole_bound_weight_arithmetic M hM w hW)

end JSP960.RemovalTerminalLaw
