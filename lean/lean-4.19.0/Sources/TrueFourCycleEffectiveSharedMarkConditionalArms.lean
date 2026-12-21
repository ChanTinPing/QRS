module

public import TrueFourCycleEffectiveArmLocality
public import TrueFourCycleEffectiveSharedMarkFubini
public import TrueFourCycleEffectiveIntegratedVertexAuto
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def effectiveSharedLeftWeight {L : ℕ} (j : Fin L)
    (ν : EffectivePathLifeKey L→Measure ℝ) (t u : ℝ) (x : Fin j.val→ℝ) : ℝ :=
  let marks := (effectiveCompleteMarkPrefix x : Fin L→ℝ)
  if EffectiveOrderedMarkWindow marks j.val u t then
    ∏ i,effectiveDeadlineTail (ν i) (effectiveLeftDeadline marks j.val t i)
  else 0

def effectiveSharedRightWeight {L : ℕ} (j : Fin L)
    (ν : EffectivePathLifeKey L→Measure ℝ) (s u : ℝ) (y : Fin j.rev.val→ℝ) : ℝ :=
  let marks := fun i : Fin L=>effectiveCompleteMarkPrefix y i.rev
  if EffectiveOrderedMarkWindow (effectiveCompleteMarkPrefix y : Fin L→ℝ) j.rev.val u s then
    ∏ i,effectiveDeadlineTail (ν i) (effectiveRightDeadline marks j.rev.val s i)
  else 0

def effectiveSharedCenterWeight {L : ℕ} (j : Fin L) (ν : EffectivePathLifeKey L→Measure ℝ)
    (t s u : ℝ) : ℝ :=
  if u<t ∧ u<s then offLifetimeTail (ν (.inr j)) u else 0

theorem effective_joint_shared_mark_weight_as_conditional_arms {L : ℕ} (j : Fin L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s : ℝ) (marks : Fin L→ℝ) :
    let d := effectiveSharedMarkData j marks
    effectiveJointMarkWeight ν (j.val+1) (j.rev.val+1) t s marks =
      effectiveSharedCenterWeight j ν t s d.2.1 *
        effectiveSharedLeftWeight j ν t d.2.1 d.1 *
        effectiveSharedRightWeight j ν s d.2.1 d.2.2 := by
  dsimp only
  let d := effectiveSharedMarkData j marks
  have hCenter : d.2.1=marks j := effective_shared_mark_data_center j marks
  have hkl : j.val+1+(j.rev.val+1)=L+1 := by rw [Fin.val_rev]; omega
  rw [effective_shared_mark_joint_weight_exact (show j.val+1≤L by omega)
    (show j.rev.val+1≤L by have h:=j.rev.isLt; omega) hkl marks t s ν]
  have hj : (⟨j.val+1-1,by omega⟩ : Fin L)=j := Fin.ext (by change j.val+1-1=j.val; omega)
  simp_rw [hj,effective_shared_mark_lifetime_product j]
  change _ = effectiveSharedCenterWeight j ν t s d.2.1 *
        effectiveSharedLeftWeight j ν t d.2.1 d.1 *
        effectiveSharedRightWeight j ν s d.2.1 d.2.2
  unfold effectiveSharedLeftWeight effectiveSharedRightWeight effectiveSharedCenterWeight
  dsimp only
  simp only [hCenter]
  have hLeft (i : Fin L) (hi : i.val<j.val) :
      effectiveCompleteMarkPrefix d.1 i=marks i :=
    effective_shared_mark_read_left_agrees j marks i hi
  have hRight (i : Fin L) (hi : i.val<j.rev.val) :
      effectiveCompleteMarkPrefix d.2.2 i=marks i.rev :=
    effective_shared_mark_read_right_agrees j marks i hi
  simp_rw [effective_left_deadline_prefix_congr _ _ hLeft,
    effective_window_prefix_congr _ _ hLeft,effective_window_prefix_congr _ _ hRight]
  have hR (i : EffectivePathLifeKey L) :
      effectiveRightDeadline (fun i=>effectiveCompleteMarkPrefix d.2.2 i.rev) j.rev.val s i =
        effectiveRightDeadline marks j.rev.val s i := by
    unfold effectiveRightDeadline
    simp_rw [Fin.rev_rev]
    exact effective_left_deadline_prefix_congr _ _ hRight s _
  simp_rw [hR]
  have hL' := effective_orders_split_at_last_mark j marks t
  have hR' := effective_orders_split_at_last_mark j.rev (fun i=>marks i.rev) s
  simp only [Fin.rev_rev] at hR'
  simp only [hL',hR']
  by_cases h1 : marks j<t
  · by_cases h2 : marks j<s
    · by_cases h3 : EffectiveOrderedMarkWindow marks j.val (marks j) t
      · by_cases h4 : EffectiveOrderedMarkWindow (fun i=>marks i.rev) j.rev.val (marks j) s
        · simp only [h1,h2,h3,h4,mul_assoc,true_and,and_true,false_and,and_false,if_true,if_false,zero_mul,mul_zero]
        · simp only [h1,h2,h3,h4,true_and,and_true,false_and,and_false,if_true,if_false,zero_mul,mul_zero]
      · simp only [h1,h2,h3,true_and,and_true,false_and,and_false,if_true,if_false,zero_mul,mul_zero]
    · simp only [h1,h2,true_and,and_true,false_and,and_false,if_true,if_false,zero_mul,mul_zero]
  · simp only [h1,true_and,and_true,false_and,and_false,if_true,if_false,zero_mul,mul_zero]

theorem effective_shared_mark_conditional_arm_probability {L : ℕ} (j : Fin L)
    (μ : Fin L→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (t s : ℝ) :
    let μL := Measure.pi fun i : Fin j.val=>μ (effectiveMeetingClockEquiv j (.inl i))
    let μR := Measure.pi fun i : Fin j.rev.val=>μ (effectiveMeetingClockEquiv j (.inr (.inr i)))
    (((Measure.pi μ).prod (Measure.pi ν))
      (EffectiveJointProbeEvent (j.val+1) (j.rev.val+1) t s)).toReal =
      ∫ u,effectiveSharedCenterWeight j ν t s u *
        (∫ x,effectiveSharedLeftWeight j ν t u x ∂μL) *
        (∫ y,effectiveSharedRightWeight j ν s u y ∂μR) ∂μ j := by
  dsimp only
  let H := effectiveJointMarkWeight ν (j.val+1) (j.rev.val+1) t s
  let μL := Measure.pi fun i : Fin j.val=>μ (effectiveMeetingClockEquiv j (.inl i))
  let μR := Measure.pi fun i : Fin j.rev.val=>μ (effectiveMeetingClockEquiv j (.inr (.inr i)))
  let f := effectiveSharedLeftWeight j ν t
  let g := effectiveSharedRightWeight j ν s
  let c := effectiveSharedCenterWeight j ν t s
  let k := fun d : EffectiveMeetingMarkData j=>c d.2.1 * f d.2.1 d.1 * g d.2.1 d.2.2
  let e := effectiveSharedMarkData j
  have hK : H=k ∘ e := funext (effective_joint_shared_mark_weight_as_conditional_arms j ν t s)
  have hH : Integrable H (Measure.pi μ) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (effective_joint_mark_weight_measurable ν _ _ t s).aestronglyMeasurable
    filter_upwards [] with x
    obtain ⟨h0,h1⟩ := effective_joint_mark_weight_bounds ν (j.val+1) (j.rev.val+1) t s x
    change ‖effectiveJointMarkWeight ν (j.val+1) (j.rev.val+1) t s x‖≤1
    rwa [Real.norm_eq_abs,abs_of_nonneg h0]
  have hPres := effective_shared_mark_data_preserves j μ
  rw [hK] at hH
  have hInt : Integrable k (μL.prod ((μ j).prod μR)) :=
    (hPres.integrable_comp_emb e.measurableEmbedding).mp hH
  rw [effective_probe_joint_probability_integral]
  change (∫ w,H w ∂Measure.pi μ) = _
  rw [hK]
  change (∫ w,k (effectiveSharedMarkData j w) ∂Measure.pi μ)=_
  rw [hPres.integral_comp' k]
  exact effective_shared_mark_conditional_fubini μL (μ j) μR f g c hInt

#print axioms effective_shared_mark_conditional_arm_probability
end
end JSP960.TrueFourCycle
