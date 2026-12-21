module

public import SATEnergyPolynomialDilation
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Cast
@[expose] public section

/-!
# Exact cumulative expansion of the Jensen-diluted cubic read

A two-variable identity, valid for real 0 <= t < 1 and 0 <= z <= 1.
It retains the cumulative complement as a positive analytic object
before converting a finite prefix to raw moments. In particular,
no pointwise inequality is interpreted as coefficientwise.
-/
noncomputable section
open scoped BigOperators
open Finset
namespace Response.SATModel.EnergyBridge

theorem cube_prefix_identity (z : ℝ) (j : ℕ) :
    1-cumulativeCompl j z = (1-z)^3 * ∑ a ∈ range (j+1), ((a+2).choose 2:ℝ)*z^a := by
  induction j with
  | zero =>
    norm_num [cumulativeCompl]
    ring
  | succ j ih =>
    rw [show j+1+1=(j+1)+1 by rfl, sum_range_succ,mul_add,← ih]
    unfold cumulativeCompl
    simp only [Nat.cast_succ,Nat.cast_choose_two,pow_succ]
    ring

theorem inverseCube_cumulative_series {z t : ℝ} (hz : z∈Set.Icc 0 1)
    (ht : t∈Set.Ico 0 1) :
    HasSum (fun j => t^j*(1-cumulativeCompl j z))
      ((1/(1-t))*((1-z)/(1-t*z))^3) := by
  have htz : ‖t*z‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1 hz.1)]
    exact (mul_le_of_le_one_right ht.1 hz.2).trans_lt ht.2
  have ht' : ‖t‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2
  have hA := hasSum_choose_mul_geometric_of_norm_lt_one 2 htz
  have hB := hasSum_geometric_of_norm_lt_one ht'
  have hNorm : Summable (fun (n : ℕ) ↦ ‖((n+2).choose 2:ℝ)*(t*z)^n‖) := by
    refine hA.summable.congr ?_
    intro n
    exact (Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg ht.1 hz.1) _))).symm
  have h := hasSum_sum_range_mul_of_summable_norm' hNorm hA.summable
    (summable_norm_geometric_of_norm_lt_one ht') hB.summable
  rw [hA.tsum_eq,hB.tsum_eq] at h
  convert h.mul_left ((1-z)^3) using 1
  · ext j
    rw [cube_prefix_identity,mul_left_comm (t^j) ((1-z)^3)]
    apply congrArg (fun a : ℝ => (1-z)^3*a)
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [mul_pow,show t^j=t^a*t^(j-a) by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp ha))]]
    ring
  · rw [div_pow]
    ring

#print axioms cube_prefix_identity
#print axioms inverseCube_cumulative_series
end Response.SATModel.EnergyBridge
