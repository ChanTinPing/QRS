module

public import TrueFourCycleEffectiveSignedFixedDuhamel
@[expose] public section

namespace JSP960.TrueFourCycle
open NormedSpace
open scoped Interval
noncomputable section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem effective_constant_ordered_evolution (P : A) (a b : ℝ) (right : Bool) :
    effectiveOrderedEvolution right a (fun _=>P) b=exp ℝ ((-(b-a)) • P) := by
  have H := effective_fixed_signed_duhamel P (fun _=>P) continuous_const
    (norm_nonneg P) (fun _=>le_rfl) a b right
  have hEq : a-b=-(b-a) := by ring
  cases right <;> simpa only [sub_self,zero_mul,mul_zero,intervalIntegral.integral_zero,
    sub_zero,hEq,Bool.false_eq_true,if_false,if_true] using H

#print axioms effective_constant_ordered_evolution
end
end JSP960.TrueFourCycle
