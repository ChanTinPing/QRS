module

public import TrueFourCycleFreshShortPhysicalTrunkWalk
public import Mathlib.Analysis.SpecialFunctions.Exp
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators

/-- An absolute tail can be paid *after* the legal-trunk subtraction.
Here b is the positive row majorant for the original normalized walk;
the same estimate applies to the signed exponential coefficient. -/
theorem off_fresh_short_trunk_tail_finite
    (K J : ℕ) (b : ℝ) (hb : 0≤b) :
    (∑ k ∈ (Finset.range J).filter (fun k => K≤k), b^k / (k.factorial:ℝ)) ≤
      (2:ℝ)⁻¹^K * (∑ k ∈ Finset.range J, (2*b)^k / (k.factorial:ℝ)) := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ (Finset.range J).filter (fun k=>K≤k),
        (2:ℝ)⁻¹^K * ((2*b)^k / (k.factorial:ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hK := (Finset.mem_filter.mp hk).2
      have hInverse : (2:ℝ)⁻¹^k ≤ (2:ℝ)⁻¹^K := by
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
      calc
        _ = (2:ℝ)⁻¹^k * ((2*b)^k / (k.factorial:ℝ)) := by
          rw [←mul_div_assoc, ←mul_pow]
          rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hInverse (by positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)

#print axioms off_fresh_short_trunk_tail_finite
end JSP960.TrueFourCycle
