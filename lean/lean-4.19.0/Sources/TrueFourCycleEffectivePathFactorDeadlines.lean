module

public import TrueFourCycleEffectivePathMeetingDeadlines
@[expose] public section

namespace JSP960.TrueFourCycle
section

/-- The open shared side uses an identical deadline in both arms. -/
theorem effective_shared_side_deadline_literal {L k l : ℕ} (hk : k≤L) (hl : l≤L)
    (h : k+l=L+1) (marks : Fin L→ℝ) (t s : ℝ) :
    let j : Fin L := ⟨k-1,by omega⟩
    effectiveLeftDeadline marks k t (.inr j)=some (marks j) ∧
      effectiveRightDeadline marks l s (.inr j)=some (marks j) := by
  dsimp only
  let j : Fin L := ⟨k-1,by omega⟩
  have hj : j.val<k := by dsimp [j]; omega
  have hjR : j.rev.val<l := by rw [Fin.val_rev]; dsimp [j]; omega
  constructor
  · rw [effectiveLeftDeadline,ite_eq_left hj]
  · change effectiveLeftDeadline (fun i=>marks i.rev) l s (.inr j.rev)=some (marks j)
    rw [effectiveLeftDeadline,ite_eq_left hjR,Fin.rev_rev]

/-- The two spoke deadlines arriving along the shared factor also use its
mark; it is these two constraints (not arbitrary neighboring lifetimes)
that can be discarded against the earlier arrivals on the other arms. -/
theorem effective_shared_factor_arrivals_literal {L k l : ℕ} (hk : k≤L) (hl : l≤L)
    (h : k+l=L+1) (marks : Fin L→ℝ) (t s : ℝ) :
    let j : Fin L := ⟨k-1,by omega⟩
    effectiveLeftDeadline marks k t (.inl j.succ)=some (marks j) ∧
      effectiveRightDeadline marks l s (.inl j.castSucc)=some (marks j) := by
  dsimp only
  let j : Fin L := ⟨k-1,by omega⟩
  have hSucc (a : Fin L→ℝ) (u : ℝ) (i : Fin L) (z : ℕ) (hz : i.val+1≤z) :
      effectiveLeftDeadline a z u (.inl i.succ)=some (a i) := by
    have hi : i.succ.val≠0 := by simp
    have hzi : i.succ.val≤z := hz
    rw [effectiveLeftDeadline,dite_eq_right hi,ite_eq_left hzi]
    rfl
  have hjk : j.val+1≤k := by change k-1+1≤k; omega
  have hjRev : j.castSucc.rev=j.rev.succ := by
    apply Fin.ext
    change (L+1)-(j.val+1)=(L-(j.val+1))+1
    have hj := j.isLt
    omega
  have hjRl : j.rev.val+1≤l := by rw [Fin.val_rev]; dsimp [j]; omega
  constructor
  · exact hSucc marks t j k hjk
  · change effectiveLeftDeadline (fun i=>marks i.rev) l s (.inl j.castSucc.rev)=some (marks j)
    rw [hjRev,hSucc _ _ j.rev l hjRl,Fin.rev_rev]

#print axioms effective_shared_side_deadline_literal
#print axioms effective_shared_factor_arrivals_literal
end
end JSP960.TrueFourCycle
