module

public import Response.Regular.DotOutsideBlend
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Nat.Choose.Sum
@[expose] public section

/-! A finite exponential tail for the fair query tape. Tilted tapes near fair
inherit this bound by a direct product-likelihood bound (no outside graph
concentration input). -/

open Finset Real
noncomputable section
namespace Response.Regular.DotOuter

theorem fair_mgf (n : ℕ) (t : ℝ) :
    (∑ j ∈ range (n+1), binWeight (1/2) n j * exp (t*(2*(j:ℝ)-n))) = (cosh t)^n := by
  rw [cosh_eq, show (exp t + exp (-t))/2 = exp t/2 + exp (-t)/2 by ring, add_pow]
  refine sum_congr rfl fun j hj => ?_
  have hle : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have hex : exp (t*(2*(j:ℝ)-n)) = (exp t)^j*(exp (-t))^(n-j) := by
    rw [← exp_natCast_mul,← exp_natCast_mul,← exp_add]
    congr 1
    push_cast [Nat.cast_sub hle]
    ring
  unfold binWeight
  rw [hex,show (1:ℝ)-1/2=1/2 by norm_num]
  simp only [div_pow]
  field_simp
  ring

theorem fair_tail (n : ℕ) (R t : ℝ) (ht : 0 ≤ t) :
    (∑ j ∈ (range (n+1)).filter (fun j : ℕ => R ≤ 2*(j:ℝ)-n), binWeight (1/2) n j) ≤
      exp ((n:ℝ)*t^2/2 - t*R) := by
  have bw_nonneg (j : ℕ) : 0 ≤ binWeight (1/2) n j := by
    unfold binWeight
    positivity
  have comp :
      (∑ j ∈ (range (n+1)).filter (fun j : ℕ => R ≤ 2*(j:ℝ)-n), binWeight (1/2) n j) * exp (t*R) ≤
         (cosh t)^n := by
    rw [← fair_mgf, Finset.sum_mul]
    refine le_trans (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hj).2 ht)) (bw_nonneg j)) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
      mul_nonneg (bw_nonneg j) (exp_pos _).le
  apply le_of_mul_le_mul_right _ (exp_pos (t*R))
  rw [← exp_add,sub_add_cancel]
  refine comp.trans ?_
  rw [show (n:ℝ)*t^2/2 = (n:ℝ)*(t^2/2) by ring,exp_natCast_mul]
  exact pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _

#print axioms fair_tail
end Response.Regular.DotOuter
