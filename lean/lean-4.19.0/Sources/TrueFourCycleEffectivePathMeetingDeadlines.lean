module

public import TrueFourCycleEffectivePathDeadlines
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
set_option linter.unnecessarySeqFocus false

theorem effective_left_spoke_none {L : ℕ} (marks : Fin L→ℝ) (k : ℕ) (t : ℝ)
    (i : Fin (L+1)) : effectiveLeftDeadline marks k t (.inl i)=none ↔ k < i.val := by
  by_cases h : i.val = 0 <;> by_cases hk : i.val ≤ k <;> simp [effectiveLeftDeadline,h,hk] <;> omega

theorem effective_left_side_none {L : ℕ} (marks : Fin L→ℝ) (k : ℕ) (t : ℝ)
    (i : Fin L) : effectiveLeftDeadline marks k t (.inr i)=none ↔ k ≤ i.val := by
  by_cases h : i.val < k <;> simp [effectiveLeftDeadline,h] <;> omega

theorem effective_right_spoke_none {L : ℕ} (marks : Fin L→ℝ) (k : ℕ) (t : ℝ)
    (i : Fin (L+1)) : effectiveRightDeadline marks k t (.inl i)=none ↔ i.val+k<L := by
  change effectiveLeftDeadline _ k t (.inl i.rev)=none ↔ _
  rw [effective_left_spoke_none,Fin.val_rev]
  omega

theorem effective_right_side_none {L : ℕ} (marks : Fin L→ℝ) (k : ℕ) (t : ℝ)
    (i : Fin L) : effectiveRightDeadline marks k t (.inr i)=none ↔ i.val+k<L := by
  change effectiveLeftDeadline _ k t (.inr i.rev)=none ↔ _
  rw [effective_left_side_none,Fin.val_rev]
  omega

/-- Two probes with exactly L accepted marks impose common lifetime conditions
on exactly the spoke at their meeting. This includes end meetings k=0 and l=0. -/
theorem effective_vertex_meeting_exact_overlap {L k l : ℕ} (h : k+l=L)
    (marks : Fin L→ℝ) (t s : ℝ) (i : EffectivePathLifeKey L) :
    (effectiveLeftDeadline marks k t i≠none ∧ effectiveRightDeadline marks l s i≠none) ↔
      i=Sum.inl (⟨k,by omega⟩ : Fin (L+1)) := by
  cases i with
  | inl i =>
    rw [ne_eq,ne_eq,effective_left_spoke_none,effective_right_spoke_none,Sum.inl.injEq,Fin.ext_iff]
    change (¬k < i.val ∧ ¬i.val+l<L) ↔ i.val=k
    omega
  | inr i =>
    rw [ne_eq,ne_eq,effective_left_side_none,effective_right_side_none]
    simp only [reduceCtorEq,iff_false]
    omega

/-- At the next sector the overlap is exactly two spokes and the shared
side edge, and no additional lifetime clock can contribute. -/
theorem effective_factor_meeting_exact_overlap {L k l : ℕ}
    (_hk : k≤L) (hl : l≤L) (h : k+l=L+1)
    (marks : Fin L→ℝ) (t s : ℝ) (i : EffectivePathLifeKey L) :
    (effectiveLeftDeadline marks k t i≠none ∧ effectiveRightDeadline marks l s i≠none) ↔
      match i with
      | .inl j => j.val=k-1 ∨ j.val=k
      | .inr j => j.val=k-1 := by
  cases i with
  | inl i =>
    rw [ne_eq,ne_eq,effective_left_spoke_none,effective_right_spoke_none]
    omega
  | inr i =>
    rw [ne_eq,ne_eq,effective_left_side_none,effective_right_side_none]
    omega

#print axioms effective_vertex_meeting_exact_overlap
#print axioms effective_factor_meeting_exact_overlap
end
end JSP960.TrueFourCycle
