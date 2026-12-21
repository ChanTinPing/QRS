module

public import TrueFourCycleIndependentOffShortFirstActualBadLabel
public import Mathlib.Data.Complex.Exponential
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

private theorem off_short_shift_factorial (x : ℝ) (k : ℕ) :
    ((k+1:ℕ):ℝ)*(x^(k+1)/((k+1).factorial:ℝ)) =
    x*(x^k/(k.factorial:ℝ)) := by
  have hk : (k.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hJ : ((k+1:ℕ):ℝ)≠0 := by positivity
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  field_simp
  ring

theorem off_short_first_factorial_moment (x : ℝ) (hx : 0≤x) (J : ℕ) :
    (∑ k∈range J,(k:ℝ)*(x^k/(k.factorial:ℝ))) ≤ x*Real.exp x := by
  cases J with
  | zero => simp; positivity
  | succ J =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,add_zero,off_short_shift_factorial,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx J) hx

/-- Exact finite budget of first-bad positions; the k factor counts
positions and b+k bounds the formerly enrolled labels. No second
factor of exp appears on the stopping horizon. -/
theorem off_short_first_reject_factorial_moment (x b : ℝ) (hx : 0≤x) (hb : 0≤b) (J : ℕ) :
    (∑ k∈range J,((k:ℝ)*(b+k))*(x^k/(k.factorial:ℝ))) ≤
      Real.exp x*((b+1)*x+x^2) := by
  cases J with
  | zero =>
    simp only [range_zero,sum_empty]
    positivity
  | succ J =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,add_zero]
    have hs (k : ℕ) :
        (((k+1:ℕ):ℝ)*(b+(k+1:ℕ)))*(x^(k+1)/((k+1).factorial:ℝ)) =
        x*((b+1)*(x^k/(k.factorial:ℝ))+(k:ℝ)*(x^k/(k.factorial:ℝ))) := by
      calc
        _ = (b+(k+1:ℕ))*(((k+1:ℕ):ℝ)*(x^(k+1)/((k+1).factorial:ℝ))) := by ring
        _ = _ := by rw [off_short_shift_factorial,Nat.cast_add,Nat.cast_one]; ring
    simp only [hs,←Finset.mul_sum,Finset.sum_add_distrib]
    calc
      _ ≤ x*((b+1)*Real.exp x+x*Real.exp x) := by
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx J) (by positivity))
          (off_short_first_factorial_moment x hx J)) hx
      _ = _ := by ring

end
end JSP960.TrueFourCycle
