module

public import Response.Regular.EndpointMarks
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Analysis.Complex.Exponential
@[expose] public section

open Finset Real
noncomputable section
namespace Response.Regular

theorem falling_cost {M r : ℕ} (h : r ≤ M) : (M/exp 1)^r ≤ (M.descFactorial r:ℝ) := by
  by_cases z : r = 0
  · simp [z]
  have p : 0 < (r:ℝ) := by positivity
  have e : ((r:ℝ) / exp 1)^r ≤ (r.factorial:ℝ) := by
    have b := Real.pow_div_factorial_le_exp _ p.le r
    rw [div_pow,← exp_natCast_mul,mul_one]
    exact (div_le_iff₀ (exp_pos _)).mpr
      (((div_le_iff₀ (by positivity)).mp b).trans_eq (mul_comm _ _))
  apply le_of_mul_le_mul_left _ (pow_pos p r)
  calc
    _ = (M:ℝ)^r * ((r:ℝ) / exp 1)^r := by rw [← mul_pow,← mul_pow]; ring
    _ ≤ (M:ℝ)^r * r.factorial := mul_le_mul_of_nonneg_left e (by positivity)
    _ ≤ _ := by
      rw [← Nat.descFactorial_self r,Nat.descFactorial_eq_prod_range,
        Nat.descFactorial_eq_prod_range,Nat.cast_prod,Nat.cast_prod]
      have b (t : ℝ) : t^r = ∏ _ ∈ range r, t := by simp
      rw [b,b,← prod_mul_distrib,← prod_mul_distrib]
      refine prod_le_prod₀ (fun _ _ => by positivity) ?_
      intro i hi
      have ip := (mem_range.mp hi).le
      rw [Nat.cast_sub ip,Nat.cast_sub (ip.trans h)]
      linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h)
        (Nat.cast_nonneg (α:=ℝ) i)]

end Response.Regular
