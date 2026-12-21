module

public import TrueFourCycleEffectiveSignedResourceProxyPathRepeatFaceAmplitude
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators Interval
noncomputable section

theorem effective_proxy_repeat_factorial_sum (P Q : Finset ℕ)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (∑ p∈P,∑ q∈Q,effectiveFactorialLengthWeight a b (p,q))≤Real.exp (a+b) := by
  have H := effective_rectangular_genfun_factorial P Q (B:=1) ha hb (by norm_num)
  simpa only [one_pow,one_mul,Finset.sum_product] using H

/-- Both positive centres use one termwise double Taylor series.
For a spoke use z=min x y, and for a face use y=x and z=x.
This bound is independent of the upper cut on arm lengths. -/
theorem effective_proxy_repeat_center_scalar (P Q : Finset ℕ)
    {U V x y z : ℝ} (hx : x≤U) (hy : y≤V) (hz : z≤x+y) :
    (∑ p∈P,∑ q∈Q,
      Real.exp z*effectiveFactorialLengthWeight (U-x) (V-y) (p,q))≤
      Real.exp (U+V) := by
  simp only [←mul_sum]
  calc
    _ ≤ Real.exp z * Real.exp ((U-x)+(V-y)) :=
      mul_le_mul_of_nonneg_left
        (effective_proxy_repeat_factorial_sum P Q (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
        (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith

#print axioms effective_proxy_repeat_center_scalar
end
end JSP960.TrueFourCycle
