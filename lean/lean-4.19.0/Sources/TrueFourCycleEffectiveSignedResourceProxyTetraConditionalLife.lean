module

public import TrueFourCycleEffectiveSignedResourceProxyTetraWinnerCylinder
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory
noncomputable section

/-- Finite renormalization of a seed lifetime on its queried event. -/
def effectiveTetraSeedCondition (μ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  (μ (Ioi t))⁻¹ • μ.restrict (Ioi t)

theorem effective_tetra_seed_condition_probability
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : μ (Ioi t)≠0) :
    IsProbabilityMeasure (effectiveTetraSeedCondition μ t) := by
  constructor
  simp only [effectiveTetraSeedCondition,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel ht (measure_ne_top _ _)

theorem effective_tetra_seed_condition_tail
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (x : ℝ) :
    offLifetimeTail (effectiveTetraSeedCondition μ t) x =
      offLifetimeTail μ (max x t)/offLifetimeTail μ t := by
  unfold offLifetimeTail effectiveTetraSeedCondition
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Ioi,
    show Ioi x∩Ioi t=Ioi (max x t) by ext y; simp [max_lt_iff],
    ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]

theorem effective_tetra_seed_condition_guaranteed
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : μ (Ioi t)≠0) {x : ℝ} (hx : x≤t) :
    offLifetimeTail (effectiveTetraSeedCondition μ t) x=1 := by
  rw [effective_tetra_seed_condition_tail μ (t:=t) x,max_eq_right hx,div_self]
  exact (ENNReal.toReal_pos ht (measure_ne_top _ _)).ne'

#print axioms effective_tetra_seed_condition_tail
end
end JSP960.TrueFourCycle

