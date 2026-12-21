module

public import TrueFourCycleEffectiveOrderedPhaseVolume
public import TrueFourCycleEffectiveArmConvolution
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory intervalIntegral
open scoped BigOperators Interval Classical
noncomputable section

/-- Convert the normalized chronological word to the actual ordered
simplex measure at its phase horizon. The outside cutoff S is just
a finite measure carrier and does not clip any coordinate in (a,b). -/
theorem effective_proxy_phase_arm_product_exact {k : ℕ}
    (w : Fin k→ℝ→ℝ) (hm : ∀ j,Measurable (w j))
    (hw : ∀ j z,|w j z|≤1)
    {S a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤S) :
    effectiveOrderedArmMass (fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S)) w a b =
      effectiveArmOrderedConvolution w a b := by
  induction k generalizing b with
  | zero =>
    simp [effectiveOrderedArmMass,EffectiveOrderedMarkWindow,EffectiveOrderedMarkPrefix,
      effectiveArmOrderedConvolution,Measure.real,Measure.pi_univ]
  | succ k ih =>
    rw [effective_finite_ordered_arm_mass_succ _ _ hm hw]
    let A := fun z=>w 0 z *
      effectiveOrderedArmMass (fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S)) (fun i=>w i.succ) a z
    have hA : (fun z=>if a<z ∧ z<b then A z else 0)= (Ioo a b).indicator A := by
      funext z
      simp only [Set.indicator, Set.mem_Ioo]
    change (∫ z,if a<z ∧ z<b then A z else 0 ∂volume.restrict (Icc (0:ℝ) S))=_
    have hSub : Ioo a b ⊆ Icc 0 S := fun _ h=>⟨ha.trans h.1.le,h.2.le.trans hb⟩
    rw [hA,MeasureTheory.integral_indicator measurableSet_Ioo,Measure.restrict_restrict_of_subset hSub,
      ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab,effectiveArmOrderedConvolution]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hab] at hz
    unfold A
    rw [ih (fun i=>w i.succ) (fun i=>hm i.succ) (fun i=>hw i.succ) hz.1 (hz.2.trans hb)]

#print axioms effective_proxy_phase_arm_product_exact
end
end JSP960.TrueFourCycle
