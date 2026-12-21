module

public import TrueFourCycleEffectiveSharedSpokeDeadline
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

def effectiveSpokeErasedArmMass {L : ℕ} (i : EffectivePathLifeKey L)
    (d : EffectivePathLifeKey L→Option ℝ) (ν : EffectivePathLifeKey L→Measure ℝ) : ℝ :=
  ∏ j∈univ.erase i,effectiveDeadlineTail (ν j) (d j)

theorem effective_spoke_erased_product_split {L k l : ℕ} (h : k+l=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (marks : Fin L→ℝ) (t s : ℝ) :
    let i : EffectivePathLifeKey L := .inl ⟨k,by omega⟩
    let a := effectiveLeftDeadline marks k t
    let b := effectiveRightDeadline marks l s
    (∏ j∈univ.erase i,effectiveDeadlineTail (ν j) (effectiveDeadlineMerge (a j) (b j))) =
    effectiveSpokeErasedArmMass i a ν * effectiveSpokeErasedArmMass i b ν := by
  classical
  dsimp only
  unfold effectiveSpokeErasedArmMass
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hne := (Finset.mem_erase.mp hj).1
  have hD := effective_vertex_meeting_exact_overlap h marks t s j
  by_cases ha : effectiveLeftDeadline marks k t j = none
  · simp [ha,effectiveDeadlineMerge,effectiveDeadlineTail,effectiveDeadlineSet]
  · have hb : effectiveRightDeadline marks l s j=none := by
      by_contra hbn
      exact hne (hD.mp ⟨ha,hbn⟩)
    rw [hb]
    cases effectiveLeftDeadline marks k t j <;> simp [effectiveDeadlineMerge,effectiveDeadlineTail,effectiveDeadlineSet]

/-- Includes both zero-length arms. Their sole resource was the
common spoke, so the private mass on that side is exactly 1. -/
theorem effective_left_zero_spoke_erased_arm {L : ℕ}
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (marks : Fin L→ℝ) (t : ℝ) :
    effectiveSpokeErasedArmMass (.inl 0) (effectiveLeftDeadline marks 0 t) ν=1 := by
  classical
  unfold effectiveSpokeErasedArmMass
  apply Finset.prod_eq_one
  intro j h
  cases j with
  | inl j =>
    have hn : j.val≠0 := by
      intro h0
      exact (Finset.mem_erase.mp h).1 (congrArg Sum.inl (Fin.ext h0))
    simp [effectiveLeftDeadline,hn,effectiveDeadlineTail,effectiveDeadlineSet]
  | inr j => simp [effectiveLeftDeadline,effectiveDeadlineTail,effectiveDeadlineSet]

theorem effective_right_zero_spoke_erased_arm {L : ℕ}
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (marks : Fin L→ℝ) (t : ℝ) :
    effectiveSpokeErasedArmMass (.inl (Fin.last L)) (effectiveRightDeadline marks 0 t) ν=1 := by
  classical
  unfold effectiveSpokeErasedArmMass
  apply Finset.prod_eq_one
  intro j h
  cases j with
  | inl j =>
    have hn : j.val≠L := by
      intro h0
      exact (Finset.mem_erase.mp h).1 (congrArg Sum.inl (Fin.ext h0))
    have hd := (effective_right_spoke_none marks 0 t j).mpr (by omega)
    simp [hd,effectiveDeadlineTail,effectiveDeadlineSet]
  | inr j =>
    have hd := (effective_right_side_none marks 0 t j).mpr (by omega)
    simp [hd,effectiveDeadlineTail,effectiveDeadlineSet]

#print axioms effective_spoke_erased_product_split
#print axioms effective_left_zero_spoke_erased_arm
#print axioms effective_right_zero_spoke_erased_arm
end
end JSP960.TrueFourCycle
