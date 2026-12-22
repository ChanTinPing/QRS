module

public import TrueFourCycleEffectiveSignedResourceProxyTetraConditionalLife
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory
noncomputable section

/-- Preterminal life law may have its usual mass at the sentinel. These
continuous clipped functions only use the actual legal clock window. -/
def effectiveTetraTailWindow (μ : Measure ℝ) (x : ℝ) : ℝ :=
  offLifetimeTail μ (min 1 (max 0 x))

theorem effective_tetra_tail_window_cont (μ : Measure ℝ)
    (h : ContinuousOn (offLifetimeTail μ) (Icc 0 1)) :
    Continuous (effectiveTetraTailWindow μ) := by
  have hC : Continuous (fun x : ℝ=>min 1 (max 0 x)) :=
    continuous_const.min (continuous_const.max continuous_id)
  apply continuousOn_univ.mp
  exact h.comp hC.continuousOn (fun x _=>⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩)

theorem effective_tetra_tail_window_eq (μ : Measure ℝ) :
    EqOn (effectiveTetraTailWindow μ) (offLifetimeTail μ) (Icc 0 1) :=
  fun x hx=>by rw [effectiveTetraTailWindow,max_eq_right hx.1,min_eq_right hx.2]

theorem effective_tetra_seed_condition_tail_continuous
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (h : ContinuousOn (offLifetimeTail μ) (Icc 0 1)) :
    ContinuousOn (offLifetimeTail (effectiveTetraSeedCondition μ t)) (Icc 0 1) := by
  rw [show offLifetimeTail (effectiveTetraSeedCondition μ t) =
    (fun x=>offLifetimeTail μ (max x t)/offLifetimeTail μ t) from
      funext (effective_tetra_seed_condition_tail μ)]
  have hC : Continuous (fun x : ℝ=>max x t) := continuous_id.max continuous_const
  exact (h.comp (hC.continuousOn (s := Icc 0 1))
    (fun x hx=>⟨hx.1.trans (le_max_left x t),max_le hx.2 ht.2⟩)).div_const _

#print axioms effective_tetra_seed_condition_tail_continuous
end
end JSP960.TrueFourCycle

