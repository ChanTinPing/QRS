module

public import TrueFourCycleEffectiveMarkSectors
public import TrueFourCycleEffectivePathVertexConditional
public import TrueFourCycleEffectiveMarkedRectangle
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def effectiveJointMarkWeight {L : ℕ} (ν : EffectivePathLifeKey L→Measure ℝ)
    (k l : ℕ) (t s : ℝ) (marks : Fin L→ℝ) : ℝ :=
  if EffectiveOrderedMarkPrefix marks k t ∧ EffectiveOrderedMarkPrefix (fun i=>marks i.rev) l s
  then ∏ i,effectiveDeadlineTail (ν i)
        (effectiveDeadlineMerge (effectiveLeftDeadline marks k t i) (effectiveRightDeadline marks l s i))
  else 0

theorem effective_many_shared_marks_joint_weight_zero {L k l : ℕ}
    (hk : k≤L) (hl : l≤L) (h : L+2≤k+l) (marks : Fin L→ℝ) (t s : ℝ)
    (ν : EffectivePathLifeKey L→Measure ℝ) :
    effectiveJointMarkWeight ν k l t s marks=0 := by
  rw [effectiveJointMarkWeight,ite_eq_right]
  exact fun hOrd=>effective_two_shared_marks_no_joint hk hl h marks t s hOrd.1 hOrd.2

theorem effective_shared_mark_joint_weight_exact {L k l : ℕ}
    (hk : k≤L) (hl : l≤L) (h : k+l=L+1) (marks : Fin L→ℝ) (t s : ℝ)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    let j : Fin L := ⟨k-1,by omega⟩
    effectiveJointMarkWeight ν k l t s marks =
      if EffectiveOrderedMarkPrefix marks k t ∧ EffectiveOrderedMarkPrefix (fun i=>marks i.rev) l s
      then offLifetimeTail (ν (.inr j)) (marks j) *
        ∏ i∈univ.erase (.inr j),effectiveDeadlineTail (ν i)
          (effectiveSharedFactorRest j (effectiveLeftDeadline marks k t)
            (effectiveRightDeadline marks l s) i)
      else 0 := by
  rw [effectiveJointMarkWeight]
  split
  · rename_i hOrd
    obtain ⟨x,y,hx,hy,hxm,hym⟩ :=
      effective_shared_factor_prior_deadlines_of_orders hk hl h marks t s hOrd.1 hOrd.2
    exact effective_joint_shared_factor_lifetimes hk hl h marks t s ν x y hx hy hxm hym
  · rfl

theorem effective_vertex_joint_minus_product_mark_weight {L k l : ℕ} (h : k+l=L)
    (marks : Fin L→ℝ) (t s : ℝ) (ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] :
    let j : EffectivePathLifeKey L := .inl ⟨k,by omega⟩
    let a := effectiveLeftDeadline marks k t
    let b := effectiveRightDeadline marks l s
    effectiveJointMarkWeight ν k l t s marks -
      effectiveLeftMarkWeight ν k t marks * effectiveRightMarkWeight ν l s marks =
      if EffectiveOrderedMarkPrefix marks k t ∧ EffectiveOrderedMarkPrefix (fun i=>marks i.rev) l s
      then (effectiveDeadlineTail (ν j) (effectiveDeadlineMerge (a j) (b j)) -
          effectiveDeadlineTail (ν j) (a j)*effectiveDeadlineTail (ν j) (b j)) *
        ∏ i∈univ.erase j,effectiveDeadlineTail (ν i) (effectiveDeadlineMerge (a i) (b i))
      else 0 := by
  dsimp only
  by_cases hL : EffectiveOrderedMarkPrefix marks k t
  · by_cases hR : EffectiveOrderedMarkPrefix (fun i=>marks i.rev) l s
    · simp only [effectiveJointMarkWeight,effectiveLeftMarkWeight,effectiveRightMarkWeight,hL,hR,
        and_self,ite_true]
      obtain ⟨x,y,hx,hy,hcov⟩ := effective_vertex_meeting_conditional_covariance h ν marks t s
      rw [hcov,hx,hy]
      simp [effectiveDeadlineMerge,effectiveDeadlineSet,effectiveDeadlineTail,offLifetimeTail]
    · simp [effectiveJointMarkWeight,effectiveLeftMarkWeight,effectiveRightMarkWeight,hL,hR]
  · simp [effectiveJointMarkWeight,effectiveLeftMarkWeight,effectiveRightMarkWeight,hL]

#print axioms effective_many_shared_marks_joint_weight_zero
#print axioms effective_shared_mark_joint_weight_exact
#print axioms effective_vertex_joint_minus_product_mark_weight
end
end JSP960.TrueFourCycle
