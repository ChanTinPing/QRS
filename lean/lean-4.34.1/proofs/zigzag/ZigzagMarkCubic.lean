module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-! A uniform cubic error for the centered exponential moment of the
local random vertex mark. The bound is summed over vertices before
taking the high-side limit. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {Ω : Type*} [Fintype Ω]

def markMean (μ f : Ω → ℝ) : ℝ := ∑ x, μ x*f x

private theorem exp_taylor₂ {x : ℝ} (h : |x| ≤ 1) : |exp x-(1+x+x^2/2)| ≤ |x|^3 := by
  have err := Real.exp_bound (n:=3) h (by norm_num)
  norm_num [Finset.sum_range_succ] at err
  refine (le_trans ?_ (mul_le_of_le_one_right (by positivity) (show (4:ℝ)/(6*3) ≤ 1 by norm_num)))
  convert err using 1; ring

theorem log_near_one {s : ℝ} (h : 1 ≤ s) : |log s-(s-1)| ≤ (s-1)^2 := by
  have hpos : 0 < s := zero_lt_one.trans_le h
  have upper := log_le_sub_one_of_pos hpos
  have lower := log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [log_inv] at lower
  rw [abs_of_nonpos (sub_nonpos.mpr upper)]
  have sq : (s-1)^2/s ≤ (s-1)^2 := div_le_self (sq_nonneg _) h
  have q : (s-1) - (1-s⁻¹) = (s-1)^2/s := by field_simp [hpos.ne']
  linarith

theorem mark_log_second (μ f : Ω → ℝ) {B : ℝ} (hB : 0 ≤ B) (small : B ≤ 1)
    (nn : ∀ x, 0 ≤ μ x) (total : ∑ x, μ x = 1) (center : markMean μ f = 0)
    (bound : ∀ x, |f x| ≤ B) :
    |log (markMean μ (fun x => exp (f x)))-markMean μ (fun x => (f x)^2)/2| ≤ 4*B^3 := by
  let M := markMean μ (fun x => exp (f x))
  let v := markMean μ (fun x => (f x)^2)
  have high : 1 ≤ M := by
    have h := sum_le_sum (s:=(univ : Finset Ω)) fun x _ =>
      mul_le_mul_of_nonneg_left (add_one_le_exp (f x)) (nn x)
    simp only [M,markMean, mul_add,mul_one,sum_add_distrib,total,show ∑ x, μ x*f x=0 from center,zero_add] at h ⊢
    exact h
  have var : v ≤ B^2 := by
    refine (sum_le_sum (g:=fun x => μ x*B^2) fun x _ => mul_le_mul_of_nonneg_left ?_ (nn x)).trans_eq ?_
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (bound x) _
    · rw [← sum_mul, total,one_mul]
  have err : |M-1-v/2| ≤ B^3 := by
    have agree : M-1-v/2 = ∑ x, μ x*(exp (f x)-(1+f x+(f x)^2/2)) := by
      have divide : ∑ x, μ x*((f x)^2/2) = (∑ x, μ x*(f x)^2)/2 := by
        simp only [div_eq_mul_inv,← mul_assoc,← sum_mul]
      simp only [M,v,markMean,mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,
        divide,total,show ∑ x, μ x*f x = 0 from center,add_zero]
      ring
    rw [agree]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun x => μ x*B^3) fun x _ => ?_).trans_eq ?_)
    · rw [abs_mul,abs_of_nonneg (nn x)]
      exact mul_le_mul_of_nonneg_left ((exp_taylor₂ ((bound x).trans small)).trans
        (pow_le_pow_left₀ (abs_nonneg _) (bound x) _)) (nn x)
    · rw [← sum_mul,total,one_mul]
  have δ : M-1 ≤ (3/2)*B^2 := by
    have c := (le_abs_self (M-1-v/2)).trans err
    nlinarith only [c,var,mul_nonneg (sq_nonneg B) (sub_nonneg.mpr small)]
  have sq : (M-1)^2 ≤ (9/4)*B^3 := by
    have h := pow_le_pow_left₀ (sub_nonneg.mpr high) δ 2
    nlinarith only [h,mul_nonneg (pow_nonneg hB 3) (sub_nonneg.mpr small)]
  calc
    _ = |(log M-(M-1))+(M-1-v/2)| := by congr 1; ring
    _ ≤ |log M-(M-1)|+|M-1-v/2| := abs_add_le ..
    _ ≤ (M-1)^2+B^3 := add_le_add (log_near_one high) err
    _ ≤ _ := by linarith [sq,pow_nonneg hB 3]

end Response.Zigzag.Replica.FibreRepair
