module

public import TrueFourCycleEffectiveDuhamelContinuous
public import TrueFourCycleEffectiveDysonSolution
public import TrueFourCycleEffectiveDuhamelIteration
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory intervalIntegral
noncomputable section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem effective_flat_backward_deriv_right (P : A) (hP : P*P=P) (b t : ℝ) :
    HasDerivAt (effectiveFlatBackward P b) (P*effectiveFlatBackward P b t) t := by
  convert effective_flat_backward_deriv P hP b t using 1
  simp only [effectiveFlatBackward, mul_add, add_mul, one_mul, mul_one,
    mul_smul_comm, smul_mul_assoc, hP]

theorem effective_dyson_flat_exact (right : Bool) (P : A) (hP : P*P=P)
    (R : ℝ→A) (hR : Continuous R) (a b C : ℝ) (hC : 0≤C)
    (hBound : ∀ t,‖P+R t‖≤C) :
    let E := effectiveOrderedEvolution right a (fun t=>P+R t)
    E b = effectiveFlatBackward P b a + effectiveDuhamelKernel right P R E a b := by
  dsimp only
  let F := fun t => P+R t
  let E := effectiveOrderedEvolution right a F
  have hAt₀ : E a=1 := effective_ordered_evolution_at_start right a F
  have hb : effectiveFlatBackward P b b=1 := by simp [effectiveFlatBackward]
  have hDiff (t : ℝ) := effective_ordered_evolution_deriv right a F
    (continuous_const.add hR) hC hBound t
  change E b = _
  cases right
  · have hh := effective_flat_left_integrating_factor P R (effectiveFlatBackward P b) E a b hR
      (effective_flat_backward_deriv P hP b)
      (fun t=>by simpa only [Bool.false_eq_true,ite_false,F] using hDiff t)
    simpa only [hb,one_mul,hAt₀,mul_one,sub_eq_add_neg,effectiveDuhamelKernel,
      Bool.false_eq_true,ite_false] using hh
  · have hh := effective_flat_right_integrating_factor P R (effectiveFlatBackward P b) E a b hR
      (effective_flat_backward_deriv_right P hP b)
      (fun t=>by simpa only [ite_true,F] using hDiff t)
    simpa only [hb,mul_one,hAt₀,one_mul,sub_eq_add_neg,effectiveDuhamelKernel,ite_true] using hh

#print axioms effective_dyson_flat_exact
end
end JSP960.TrueFourCycle
