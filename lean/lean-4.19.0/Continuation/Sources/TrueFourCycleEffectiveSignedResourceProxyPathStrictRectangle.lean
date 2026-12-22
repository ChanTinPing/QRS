module

public import TrueFourCycleEffectiveSignedResourceProxyTetraMarkClip
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral JSP960.BookPrivateCavity
open scoped Interval
noncomputable section

/-- The two distinct independently uniform physical named marks can be
clipped without reordering them or identifying them. This is an exact
nested-integral identity, not an estimate of a forbidden event. -/
theorem effective_proxy_strict_clock_rectangle
    (F : ℝ→ℝ→ℝ) {t s : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) :
    (∫ a,∫ b,if a<t ∧ b<s then F a b else 0 ∂clockMeasure ∂clockMeasure) =
      ∫ a in (0:ℝ)..t,∫ b in (0:ℝ)..s,F a b := by
  unfold clockMeasure
  rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  calc
    _ = ∫ a in (0:ℝ)..1,if a<t then (∫ b in (0:ℝ)..s,F a b) else 0 := by
      apply intervalIntegral.integral_congr
      intro a _
      by_cases ha : a<t
      · simp only [ha,true_and,ite_true]
        rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
        exact effective_proxy_tetra_strict_mark_clip (F a) hs
      · simp [ha]
    _ = _ := effective_proxy_tetra_strict_mark_clip _ ht

#print axioms effective_proxy_strict_clock_rectangle
end
end JSP960.TrueFourCycle
