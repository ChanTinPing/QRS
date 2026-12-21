module

public import TrueFourCycleEffectiveSharedSpokeErasedArms
public import TrueFourCycleEffectiveSharedFactorArmSplit
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

theorem effective_spoke_peel_terminal_rim {K : Type*} [Fintype K] [DecidableEq K]
    (f g : K→ℝ) {i j : K} (hij : j≠i)
    (hi : g i=1) (hj : g j=1) (hEq : ∀ k, k≠i→k≠j→f k=g k) :
    ∏ k∈univ.erase i, f k = f j*(∏ k,g k) := by
  have hm : j∈(univ : Finset K).erase i := mem_erase.mpr ⟨hij,mem_univ _⟩
  have he : ∏ k∈((univ : Finset K).erase i).erase j,f k =
      ∏ k∈((univ : Finset K).erase i).erase j,g k := by
    apply prod_congr rfl
    intro k hk
    exact hEq k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
  calc
    _ = (∏ k∈((univ : Finset K).erase i).erase j,f k)*f j := (prod_erase_mul (univ.erase i) f hm).symm
    _ = (∏ k∈((univ : Finset K).erase i).erase j,g k)*g j*f j := by rw [he,hj,mul_one]
    _ = (∏ k∈(univ : Finset K).erase i,g k)*g i*f j := by rw [prod_erase_mul (univ.erase i) g hm,hi,mul_one]
    _ = _ := by rw [prod_erase_mul univ g (mem_univ i),mul_comm]

theorem effective_left_spoke_private_last_rim {L : ℕ} (j : Fin L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (marks : Fin L→ℝ) (t : ℝ) :
    effectiveSpokeErasedArmMass (.inl j.succ) (effectiveLeftDeadline marks (j.val+1) t) ν =
      offLifetimeTail (ν (.inr j)) (marks j)*
        (∏ i,effectiveDeadlineTail (ν i) (effectiveLeftDeadline marks j.val t i)) := by
  classical
  unfold effectiveSpokeErasedArmMass
  have hR : effectiveDeadlineTail (ν (.inr j))
      (effectiveLeftDeadline marks (j.val+1) t (.inr j)) = offLifetimeTail (ν (.inr j)) (marks j) := by
    simp [effectiveLeftDeadline, effectiveDeadlineTail,effectiveDeadlineSet,offLifetimeTail]
  rw [←hR]
  apply effective_spoke_peel_terminal_rim _ _ (by simp)
  · have h0 := (effective_left_spoke_none marks j.val t j.succ).mpr (by simp)
    rw [h0]
    simp [effectiveDeadlineTail,effectiveDeadlineSet]
  · have h0 := (effective_left_side_none marks j.val t j).mpr le_rfl
    rw [h0]
    simp [effectiveDeadlineTail,effectiveDeadlineSet]
  · intro k hi hr
    rw [effective_left_deadline_remove_last j marks t k hi hr]

theorem effective_right_spoke_private_last_rim {L : ℕ} (j : Fin L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (marks : Fin L→ℝ) (s : ℝ) :
    effectiveSpokeErasedArmMass (.inl j.castSucc) (effectiveRightDeadline marks (j.rev.val+1) s) ν =
      offLifetimeTail (ν (.inr j)) (marks j)*
        (∏ i,effectiveDeadlineTail (ν i) (effectiveRightDeadline marks j.rev.val s i)) := by
  classical
  unfold effectiveSpokeErasedArmMass
  have hR : effectiveDeadlineTail (ν (.inr j))
      (effectiveRightDeadline marks (j.rev.val+1) s (.inr j)) = offLifetimeTail (ν (.inr j)) (marks j) := by
    simp [effectiveRightDeadline,effectivePathLifeRev,effectiveLeftDeadline,
      effectiveDeadlineTail,effectiveDeadlineSet,offLifetimeTail]
  rw [←hR]
  apply effective_spoke_peel_terminal_rim _ _ (by simp)
  · have h0 := (effective_right_spoke_none marks j.rev.val s j.castSucc).mpr (by
      rw [Fin.val_rev]
      change j.val + (L - (j.val + 1)) < L
      omega)
    rw [h0]
    simp [effectiveDeadlineTail,effectiveDeadlineSet]
  · have h0 := (effective_right_side_none marks j.rev.val s j).mpr (by rw [Fin.val_rev]; omega)
    rw [h0]
    simp [effectiveDeadlineTail,effectiveDeadlineSet]
  · intro k hi hr
    rw [effective_right_deadline_remove_last j marks s k hi hr]

#print axioms effective_left_spoke_private_last_rim
#print axioms effective_right_spoke_private_last_rim
end
end JSP960.TrueFourCycle
