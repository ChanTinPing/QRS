module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Response.Regular.PivotWays
@[expose] public section

open Finset Filter Topology Real Stirling
noncomputable section
namespace Response.Regular.Pivot

def energy (n : ℕ) := n*log n
def correction (n : ℕ) := (n.factorial:ℝ) / exp (energy n - n)

theorem correction_pos (n : ℕ) : 0 < correction n := by unfold correction; positivity

theorem correction_zero : correction 0 = 1 := by simp [correction,energy]

theorem correction_formula {n : ℕ} (h : 0 < n) :
    correction n = √(2*(n:ℝ)) * stirlingSeq n := by
  have a : exp (energy n - n) = ((n:ℝ)/exp 1)^n := by
    rw [energy,exp_sub,exp_natCast_mul,exp_log (by positivity)]
    rw [div_pow,← exp_natCast_mul,mul_one]
  rw [correction,a,stirlingSeq]
  have z : 0 < √(2*(n:ℝ)) := by positivity
  field_simp

theorem correction_limit : Tendsto (fun n : ℕ => correction n / √(n:ℝ)) atTop (𝓝 (√(2*π))) := by
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  refine (tendsto_stirlingSeq_sqrt_pi.const_mul (√2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
  rw [correction_formula h,sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have z : 0 < √(n:ℝ) := by positivity
  field_simp

variable {X : Type} [Fintype X]

def scale (N : ℕ) (t : X → ℕ) := correction N / ∏ x, correction (t x)
def action (N : ℕ) (t : X → ℕ) := energy N - ∑ x, energy (t x)

theorem scale_pos (N : ℕ) (t : X → ℕ) : 0 < scale N t :=
  div_pos (correction_pos _) (prod_pos fun _ _ => correction_pos _)

theorem stirling (N : ℕ) (t : X → ℕ) (size : ∑ x, t x = N) :
    ((N.factorial:ℝ) / ∏ x, ((t x).factorial:ℝ)) = scale N t * exp (action N t) := by
  have f (m) : (m.factorial:ℝ) = correction m * exp (energy m - m) :=
    (div_mul_cancel₀ _ (exp_pos _).ne').symm
  simp only [f,prod_mul_distrib,← Real.exp_sum,sum_sub_distrib,← Nat.cast_sum,size]
  rw [mul_div_mul_comm,← exp_sub,sub_sub_sub_cancel_right]
  rfl

end Response.Regular.Pivot
