module

public import TrueFourCycleEffectiveSignedResourceProxyTetraExactWinner
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
noncomputable section

theorem effective_proxy_tetra_strict_mark_clip (f : ℝ→ℝ) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    (∫ y in (0:ℝ)..1,if y<x then f y else 0)=∫ y in (0:ℝ)..x,f y := by
  have H : (fun y=>(if y<x then f y else 0))=(Iio x).indicator f := by
    ext y
    simp [Set.indicator]
  have hSet : Iio x ∩ Ioc (0:ℝ) 1 = Ioo 0 x := by
    ext y
    simp only [mem_inter_iff,mem_Iio,mem_Ioc,mem_Ioo]
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      exact ⟨h₂,h₁⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₂,h₁,h₂.le.trans hx.2⟩
  rw [H,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    intervalIntegral.integral_of_le hx.1, MeasureTheory.integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, hSet, integral_Ioc_eq_integral_Ioo]

theorem effective_proxy_tetra_clip_integrable (f : ℝ→ℝ) (hf : Continuous f) (x : ℝ) :
    IntervalIntegrable (fun y=> if y<x then f y else 0) volume 0 1 := by
  have H : (fun y=>(if y<x then f y else 0))=(Iio x).indicator f := by
    ext y
    simp [Set.indicator]
  rw [H,intervalIntegrable_iff]
  exact Integrable.indicator (hf.intervalIntegrable (μ:=volume) 0 1).def' measurableSet_Iio

#print axioms effective_proxy_tetra_strict_mark_clip
#print axioms effective_proxy_tetra_clip_integrable
end
end JSP960.TrueFourCycle

