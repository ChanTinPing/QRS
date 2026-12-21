module

public import TrueFourCycleEffectiveUniformArmIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem effective_prefix_product_cast {L k : ℕ} (hk : k≤L) (f : Fin L→ℝ) :
    (∏ i : Fin L, if i.val<k then f i else 1) = ∏ i : Fin k,f (i.castLE hk) := by
  classical
  rw [←Finset.prod_filter]
  apply Finset.prod_bij (fun i hi => ⟨i.val,(mem_filter.mp hi).2⟩)
  · simp
  · intro i hi j hj h
    exact Fin.ext (congrArg (fun z : Fin k=>z.val) h)
  · intro i _
    exact ⟨i.castLE hk,mem_filter.mpr ⟨mem_univ _,i.isLt⟩,rfl⟩
  · intro i hi
    rfl

theorem effective_completed_window_iff {L k : ℕ} (hk : k≤L)
    (x : Fin k→ℝ) (a b : ℝ) :
    EffectiveOrderedMarkWindow (effectiveCompleteMarkPrefix x : Fin L→ℝ) k a b ↔
      EffectiveOrderedMarkWindow x k a b := by
  unfold EffectiveOrderedMarkWindow EffectiveOrderedMarkPrefix
  constructor
  · rintro ⟨⟨hU,hO⟩,hL⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i hi
      simpa [effectiveCompleteMarkPrefix, i.isLt] using hU (i.castLE hk) i.isLt
    · intro i j hij hj
      simpa [effectiveCompleteMarkPrefix, i.isLt,j.isLt] using
        hO (i.castLE hk) (j.castLE hk) hij j.isLt
    · intro i hi
      simpa [effectiveCompleteMarkPrefix, i.isLt] using hL (i.castLE hk) i.isLt
  · rintro ⟨⟨hU,hO⟩,hL⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i hi
      simpa [effectiveCompleteMarkPrefix,hi] using hU ⟨i.val,hi⟩ hi
    · intro i j hij hj
      have hi : i.val<k := hij.trans hj
      simpa [effectiveCompleteMarkPrefix,hi,hj] using hO ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij hj
    · intro i hi
      simpa [effectiveCompleteMarkPrefix,hi] using hL ⟨i.val,hi⟩ hi

def effectiveLeftRimWeight {L : ℕ} (j : Fin L) (ν : EffectivePathLifeKey L→Measure ℝ)
    (i : Fin j.val) (u : ℝ) : ℝ :=
  let k : Fin L := i.castLE j.isLt.le
  offLifetimeTail (ν (.inl k.succ)) u * offLifetimeTail (ν (.inr k)) u

def effectiveRightRimWeight {L : ℕ} (j : Fin L) (ν : EffectivePathLifeKey L→Measure ℝ)
    (i : Fin j.rev.val) (u : ℝ) : ℝ :=
  let k : Fin L := i.castLE j.rev.isLt.le
  offLifetimeTail (ν (.inl k.succ.rev)) u * offLifetimeTail (ν (.inr k.rev)) u

theorem effective_shared_left_weight_arm_chart {L : ℕ} (j : Fin L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (t u : ℝ) (x : Fin j.val→ℝ) :
    effectiveSharedLeftWeight j ν t u x =
      offLifetimeTail (ν (.inl 0)) t *
        (if EffectiveOrderedMarkWindow x j.val u t then
          ∏ i,effectiveLeftRimWeight j ν i (x i)
         else 0) := by
  unfold effectiveSharedLeftWeight
  dsimp only
  rw [effective_left_lifetime_product_by_steps]
  simp_rw [effective_completed_window_iff j.isLt.le]
  rw [effective_prefix_product_cast j.isLt.le]
  rw [mul_ite,mul_zero]
  congr 2
  apply prod_congr rfl
  intro i _
  simp [effectiveLeftRimWeight,effectiveCompleteMarkPrefix,i.isLt]

theorem effective_shared_right_weight_arm_chart {L : ℕ} (j : Fin L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (s u : ℝ) (y : Fin j.rev.val→ℝ) :
    effectiveSharedRightWeight j ν s u y =
      offLifetimeTail (ν (.inl (Fin.last L))) s *
        (if EffectiveOrderedMarkWindow y j.rev.val u s then
          ∏ i,effectiveRightRimWeight j ν i (y i)
         else 0) := by
  unfold effectiveSharedRightWeight
  dsimp only
  rw [effective_right_lifetime_product_by_steps]
  simp_rw [Fin.rev_rev,effective_completed_window_iff j.rev.isLt.le]
  rw [effective_prefix_product_cast j.rev.isLt.le]
  rw [mul_ite,mul_zero]
  congr 2
  apply prod_congr rfl
  intro i _
  simp [effectiveRightRimWeight,effectiveCompleteMarkPrefix,i.isLt]

theorem effective_shared_conditional_arm_mass_chart {L : ℕ} (j : Fin L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (t s u : ℝ) :
    (∫ x,effectiveSharedLeftWeight j ν t u x ∂
      (Measure.pi fun _ : Fin j.val=>JSP960.BookPrivateCavity.clockMeasure)) =
      offLifetimeTail (ν (.inl 0)) t * effectiveUniformArmMass (effectiveLeftRimWeight j ν) u t ∧
    (∫ y,effectiveSharedRightWeight j ν s u y ∂
      (Measure.pi fun _ : Fin j.rev.val=>JSP960.BookPrivateCavity.clockMeasure)) =
      offLifetimeTail (ν (.inl (Fin.last L))) s * effectiveUniformArmMass (effectiveRightRimWeight j ν) u s := by
  constructor
  · simp_rw [effective_shared_left_weight_arm_chart j ν t u]
    exact integral_const_mul _ _
  · simp_rw [effective_shared_right_weight_arm_chart j ν s u]
    exact integral_const_mul _ _

#print axioms effective_shared_conditional_arm_mass_chart
end
end JSP960.TrueFourCycle
