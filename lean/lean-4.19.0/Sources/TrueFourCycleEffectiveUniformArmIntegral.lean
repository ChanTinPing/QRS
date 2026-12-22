module

public import TrueFourCycleEffectiveOrderedArmIntegral
public import BookPrivateCavityTape
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset intervalIntegral
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev effectiveUniformArmMass {k : ℕ} (w : Fin k→ℝ→ℝ) (a b : ℝ) : ℝ :=
  effectiveOrderedArmMass (fun _ : Fin k => JSP960.BookPrivateCavity.clockMeasure) w a b

theorem effective_uniform_arm_mass_zero (w : Fin 0→ℝ→ℝ) (a b : ℝ) :
    effectiveUniformArmMass w a b=1 := by
  have hh (x : Fin 0→ℝ) : EffectiveOrderedMarkWindow x 0 a b := by
    unfold EffectiveOrderedMarkWindow EffectiveOrderedMarkPrefix
    exact ⟨⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩,fun i=>Fin.elim0 i⟩
  simp [effectiveUniformArmMass,effectiveOrderedArmMass,hh]

theorem effective_uniform_arm_mass_succ {k : ℕ} (w : Fin (k+1)→ℝ→ℝ)
    (hMeas : ∀ i,Measurable (w i)) (hB : ∀ i u, |w i u|≤1)
    {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    effectiveUniformArmMass w a b =
      ∫ z in a..b,w 0 z*effectiveUniformArmMass (fun i=>w i.succ) a z := by
  rw [effectiveUniformArmMass,effective_ordered_arm_mass_succ _ w hMeas hB a b]
  let f : ℝ→ℝ := fun z=>w 0 z*effectiveUniformArmMass (fun i=>w i.succ) a z
  have hF (z : ℝ) : (if a<z ∧ z<b then f z else 0) = (Ioo a b).indicator f z := by
    by_cases h : a<z ∧ z<b
    · rw [ite_eq_left h,indicator_of_mem (show z∈Ioo a b from h)]
    · rw [ite_eq_right h,indicator_of_notMem (show z∉Ioo a b from h)]
  change (∫ z, (if a<z ∧ z<b then f z else 0) ∂JSP960.BookPrivateCavity.clockMeasure)=_
  simp_rw [hF]
  rw [MeasureTheory.integral_indicator measurableSet_Ioo]
  unfold JSP960.BookPrivateCavity.clockMeasure
  rw [Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo a b⊆Ioc (0:ℝ) 1 from fun t ht=>⟨ha.trans_lt ht.1,ht.2.le.trans hb⟩),
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab]

#print axioms effective_uniform_arm_mass_succ
end
end JSP960.TrueFourCycle
