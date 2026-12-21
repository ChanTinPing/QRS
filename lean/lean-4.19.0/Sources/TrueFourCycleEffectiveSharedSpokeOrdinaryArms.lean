module

public import TrueFourCycleEffectiveSharedSpokeConditionalIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def effectiveSpokeLeftStep {L p : ℕ} (hp : p≤L)
    (ν : EffectivePathLifeKey L→Measure ℝ) (i : Fin p) (u : ℝ) : ℝ :=
  let j := i.castLE hp
  offLifetimeTail (ν (.inl j.succ)) u * offLifetimeTail (ν (.inr j)) u

def effectiveSpokeRightStep {L p : ℕ} (hp : p≤L)
    (ν : EffectivePathLifeKey L→Measure ℝ) (i : Fin p) (u : ℝ) : ℝ :=
  let j := i.castLE hp
  offLifetimeTail (ν (.inl j.succ.rev)) u * offLifetimeTail (ν (.inr j.rev)) u

theorem effective_spoke_left_arm_steps {L p : ℕ} (hp : p≤L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t a : ℝ) (x : Fin p→ℝ) :
    effectiveSpokeLeftArm ν t a x =
      offLifetimeTail (ν (.inl 0)) t *
        (if EffectiveOrderedMarkWindow x p a t then ∏ i,effectiveSpokeLeftStep hp ν i (x i) else 0) := by
  unfold effectiveSpokeLeftArm
  rw [effective_left_lifetime_product_by_steps]
  simp_rw [effective_completed_window_iff hp]
  rw [effective_prefix_product_cast hp,mul_ite,mul_zero]
  congr 2
  apply prod_congr rfl
  intro i _
  simp [effectiveSpokeLeftStep,effectiveCompleteMarkPrefix,i.isLt]

theorem effective_spoke_right_arm_steps {L q : ℕ} (hq : q≤L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (s b : ℝ) (y : Fin q→ℝ) :
    effectiveSpokeRightArm ν s b y =
      offLifetimeTail (ν (.inl (Fin.last L))) s *
        (if EffectiveOrderedMarkWindow y q b s then ∏ i,effectiveSpokeRightStep hq ν i (y i) else 0) := by
  unfold effectiveSpokeRightArm
  rw [effective_right_lifetime_product_by_steps]
  simp_rw [Fin.rev_rev,effective_completed_window_iff hq]
  rw [effective_prefix_product_cast hq,mul_ite,mul_zero]
  congr 2
  apply prod_congr rfl
  intro i _
  simp [effectiveSpokeRightStep,effectiveCompleteMarkPrefix,i.isLt]

theorem effective_spoke_ordinary_arm_mass {L p q : ℕ} (hp : p≤L) (hq : q≤L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s a b : ℝ) :
    (∫ x,effectiveSpokeLeftArm ν t a x ∂
      (Measure.pi fun _ : Fin p=>JSP960.BookPrivateCavity.clockMeasure)) =
      offLifetimeTail (ν (.inl 0)) t * effectiveUniformArmMass (effectiveSpokeLeftStep hp ν) a t ∧
    (∫ y,effectiveSpokeRightArm ν s b y ∂
      (Measure.pi fun _ : Fin q=>JSP960.BookPrivateCavity.clockMeasure)) =
      offLifetimeTail (ν (.inl (Fin.last L))) s * effectiveUniformArmMass (effectiveSpokeRightStep hq ν) b s := by
  constructor
  · simp_rw [effective_spoke_left_arm_steps hp ν t a]
    exact integral_const_mul _ _
  · simp_rw [effective_spoke_right_arm_steps hq ν s b]
    exact integral_const_mul _ _

#print axioms effective_spoke_ordinary_arm_mass
end
end JSP960.TrueFourCycle
