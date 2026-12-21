module

public import TrueFourCycleEffectivePathMeetingDeadlines
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

theorem effective_vertex_meeting_conditional_covariance {L k l : ℕ} (h : k+l=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (marks : Fin L→ℝ) (t s : ℝ) :
    let left := effectiveLeftDeadline marks k t
    let right := effectiveRightDeadline marks l s
    let i : EffectivePathLifeKey L := .inl ⟨k,by omega⟩
    ∃ x y : ℝ, left i=some x ∧ right i=some y ∧
      (∏ j,effectiveDeadlineTail (ν j) (effectiveDeadlineMerge (left j) (right j))) -
      (∏ j,effectiveDeadlineTail (ν j) (left j))*(∏ j,effectiveDeadlineTail (ν j) (right j)) =
      (offLifetimeTail (ν i) (max x y)-offLifetimeTail (ν i) x*offLifetimeTail (ν i) y) *
       ∏ j∈univ.erase i,effectiveDeadlineTail (ν j) (effectiveDeadlineMerge (left j) (right j)) := by
  classical
  dsimp only
  let i : EffectivePathLifeKey L := .inl ⟨k,by omega⟩
  have hi := (effective_vertex_meeting_exact_overlap h marks t s i).mpr rfl
  obtain ⟨x,hx⟩ : ∃ x,effectiveLeftDeadline marks k t i=some x := by
    cases hL : effectiveLeftDeadline marks k t i with
    | none => exact (hi.1 hL).elim
    | some x => exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ : ∃ y,effectiveRightDeadline marks l s i=some y := by
    cases hR : effectiveRightDeadline marks l s i with
    | none => exact (hi.2 hR).elim
    | some y => exact ⟨y,rfl⟩
  refine ⟨x,y,hx,hy,?_⟩
  refine effective_deadline_single_shared_covariance ν _ _ i hx hy ?_
  intro j hj
  by_contra hh
  push_neg at hh
  exact hj ((effective_vertex_meeting_exact_overlap h marks t s j).mp hh)

#print axioms effective_vertex_meeting_conditional_covariance
end
end JSP960.TrueFourCycle
