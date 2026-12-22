module

public import TrueFourCycleEffectivePathFactorDeadlines
@[expose] public section

namespace JSP960.TrueFourCycle
section

/-- The other arm's previously reached spoke uses the preceding mark,
except at an empty earlier arm where it uses the outer horizon. -/
theorem effective_previous_spoke_deadline_left {L : ℕ} (marks : Fin L→ℝ) (t : ℝ)
    (k : ℕ) (j : Fin L) (hk : j.val≤k) :
    effectiveLeftDeadline marks k t (.inl j.castSucc)=
      if _h : j.val=0 then some t else some (marks ⟨j.val-1,by omega⟩) := by
  by_cases h0 : j.val=0
  · have h0' : j.castSucc.val=0 := h0
    rw [effectiveLeftDeadline,dite_eq_left h0',dite_eq_left h0]
  · have h0' : j.castSucc.val≠0 := h0
    have hk' : j.castSucc.val≤k := hk
    rw [effectiveLeftDeadline,dite_eq_right h0',ite_eq_left hk',dite_eq_right h0]
    rfl

theorem effective_previous_spoke_deadline_right {L : ℕ} (marks : Fin L→ℝ) (s : ℝ)
    (l : ℕ) (j : Fin L) (hl : j.rev.val≤l) :
    effectiveRightDeadline marks l s (.inl j.succ)=
      if _h : j.rev.val=0 then some s else some (marks (⟨j.rev.val-1,by omega⟩ : Fin L).rev) := by
  have he : j.succ.rev=j.rev.castSucc := by
    apply Fin.ext
    change (L+1)-(j.val+1+1)=L-(j.val+1)
    omega
  change effectiveLeftDeadline (fun i=>marks i.rev) l s (.inl j.succ.rev)=_
  rw [he,effective_previous_spoke_deadline_left _ _ _ _ hl]

#print axioms effective_previous_spoke_deadline_left
#print axioms effective_previous_spoke_deadline_right
end
end JSP960.TrueFourCycle
