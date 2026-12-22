module

public import TrueFourCycleEffectivePathFactorConditional
public import TrueFourCycleEffectivePathFactorPrior
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

def effectiveSharedFactorRest {L : ℕ} (j : Fin L) (l r : EffectivePathLifeKey L→Option ℝ)
    (i : EffectivePathLifeKey L) : Option ℝ :=
  if i=Sum.inl j.castSucc then l i else if i=Sum.inl j.succ then r i
  else effectiveDeadlineMerge (l i) (r i)

/-- The shared mark is integrated once and has exactly one factor-specific
outside lifetime. The already-reached adjacent spoke deadlines on the
opposite sides are preserved. Their dominance is the needed order claim,
not probabilistic independence of those physical spokes. -/
theorem effective_joint_shared_factor_lifetimes {L k l : ℕ}
    (hk : k≤L) (hl : l≤L) (h : k+l=L+1) (marks : Fin L→ℝ) (t s : ℝ)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    let j : Fin L := ⟨k-1,by omega⟩
    let a := effectiveLeftDeadline marks k t
    let b := effectiveRightDeadline marks l s
    ∀ x y, a (.inl j.castSucc)=some x → b (.inl j.succ)=some y →
      marks j≤x → marks j≤y →
      (∏ i,effectiveDeadlineTail (ν i) (effectiveDeadlineMerge (a i) (b i))) =
      offLifetimeTail (ν (.inr j)) (marks j) *
        ∏ i∈univ.erase (.inr j),effectiveDeadlineTail (ν i) (effectiveSharedFactorRest j a b i) := by
  classical
  dsimp only
  let j : Fin L := ⟨k-1,by omega⟩
  let a := effectiveLeftDeadline marks k t
  let b := effectiveRightDeadline marks l s
  have hSide : a (.inr j)=some (marks j) ∧ b (.inr j)=some (marks j) :=
    effective_shared_side_deadline_literal hk hl h marks t s
  have hSpoke : a (.inl j.succ)=some (marks j) ∧ b (.inl j.castSucc)=some (marks j) :=
    effective_shared_factor_arrivals_literal hk hl h marks t s
  have hDiff : (Sum.inl j.succ : EffectivePathLifeKey L)≠Sum.inl j.castSucc := by
    intro hh
    have hVal := congrArg Fin.val (Sum.inl.inj hh)
    change j.val+1=j.val at hVal
    omega
  change ∀ x y, a (.inl j.castSucc)=some x → b (.inl j.succ)=some y →
      marks j≤x → marks j≤y → _
  intro x y hx hy hmx hmy
  refine effective_shared_factor_conditional_product ν a b _ (.inr j) (marks j)
    hSide.1 hSide.2 (fun i _=>?_ )
  by_cases hleft : i=Sum.inl j.castSucc
  · subst i
    rw [effectiveSharedFactorRest,ite_eq_left rfl]
    change effectiveDeadlineMerge (a (.inl j.castSucc)) (b (.inl j.castSucc))=a (.inl j.castSucc)
    rw [hx,hSpoke.2]
    simp [effectiveDeadlineMerge,max_eq_left hmx]
  · by_cases hright : i=Sum.inl j.succ
    · subst i
      rw [effectiveSharedFactorRest,ite_eq_right hDiff,ite_eq_left rfl]
      change effectiveDeadlineMerge (a (.inl j.succ)) (b (.inl j.succ))=b (.inl j.succ)
      rw [hSpoke.1,hy]
      exact effective_merge_of_earlier_order hmy
    · rw [effectiveSharedFactorRest,ite_eq_right hleft,ite_eq_right hright]

#print axioms effective_joint_shared_factor_lifetimes
end
end JSP960.TrueFourCycle
