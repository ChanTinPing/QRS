module

public import TrueFourCycleEffectiveDysonRectangleLimit
public import Mathlib.Analysis.SpecialFunctions.Exponential
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem effective_ordered_dyson_partial_norm
    (right : Bool) (a b : ℝ) (F : ℝ→A) (hF : Continuous F)
    {C : ℝ} (hC : 0≤C) (hB : ∀ t,‖F t‖≤C) (K : ℕ) :
    ‖∑ j∈Finset.range K,orderedLinkDyson right a F (fun _=>1) j b‖ ≤
      ‖(1:A)‖*Real.exp (C*|b-a|) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j∈Finset.range K, ‖(1:A)‖ * ((C*|b-a|)^j/(j.factorial:ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [mul_pow,mul_div_assoc,mul_assoc] using
        effective_ordered_dyson_factorial right a F (fun _=>1) hF continuous_const hC hB
          (fun _=>le_rfl : ∀ t : ℝ, ‖(1:A)‖≤‖(1:A)‖) j b
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial (C*|b-a|)).sum_le_tsum _ (fun i _=>by positivity)

#print axioms effective_ordered_dyson_partial_norm
end
end JSP960.TrueFourCycle
