module

public import CriticalQuerySupercriticalBernoulliVariance
public import CriticalQueryActualLateNativeReferenceCyclicConditionalKernel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section

theorem native_finite_variance_centered {A : Type*} [Fintype A] (P : FiniteLaw A) (f : A→ℝ) :
    nativeFiniteLawVariance P f=pathMean P (fun w=>(f w-pathMean P f)^2) := by
  let μ := pathMean P f
  have h : ∑ w,P.mass w*(f w-μ)^2 =
      (∑ w,P.mass w*f w^2)-2*μ*(∑ w,P.mass w*f w)+μ^2*(∑ w,P.mass w) := by
    rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro w _
    ring
  unfold nativeFiniteLawVariance
  change pathMean P (fun w=>f w^2)-μ^2=_
  unfold pathMean
  change _=(∑ w,P.mass w*(f w-μ)^2)
  rw [h,P.total]
  change _=(∑ w,P.mass w*f w^2)-2*μ*μ+μ^2*1
  ring

theorem native_finite_event_chebyshev {A : Type*} [Fintype A] (P : FiniteLaw A)
    (f : A→ℝ) (a : A→Prop) (M : ℝ) (hM : 0<M)
    (h : ∀ w,a w→M≤|f w-pathMean P f|) :
    eventProb P a≤nativeFiniteLawVariance P f/M^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hM)).mpr
  rw [native_finite_variance_centered]
  unfold eventProb pathMean
  rw [sum_mul]
  apply sum_le_sum
  intro w _
  by_cases hw : a w
  · rw [ite_eq_left hw]
    have hh : M^2≤(f w-pathMean P f)^2 := by
      rw [←sq_abs (f w-pathMean P f)]
      exact pow_le_pow_left₀ hM.le (h w hw) 2
    exact mul_le_mul_of_nonneg_left hh (P.nonneg w)
  · rw [ite_eq_right hw,zero_mul]
    exact mul_nonneg (P.nonneg w) (sq_nonneg _)

theorem native_eventProb_or_le {A : Type*} [Fintype A] (P : FiniteLaw A) (a b : A→Prop) :
    eventProb P (fun x=>a x∨b x)≤eventProb P a+eventProb P b := by
  unfold eventProb
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases ha : a x <;> by_cases hb : b x <;> simp [ha,hb,P.nonneg x]

#print axioms native_finite_event_chebyshev
end
end JSP960.CriticalQuery.FixedSample

