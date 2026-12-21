module

public import Mathlib.Data.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- At fixed positive count u+1 there are u+1 possible common
prefix lengths. Each binomial arm sum contributes the same 2^u
after the k common transitions with two exits. -/
theorem off_thin_positive_fork_layout_count (u : ℕ) :
    (∑ k∈range (u+1),∑ a∈range (u-k+1),
      (2:ℝ)^k*((u-k).choose a:ℝ)) = (u+1:ℝ)*2^u := by
  have hRow (k : ℕ) (hk : k∈range (u+1)) :
      (∑ a∈range (u-k+1),(2:ℝ)^k*((u-k).choose a:ℝ))=2^u := by
    rw [←Finset.mul_sum]
    have hB : (∑ a∈range (u-k+1),((u-k).choose a:ℝ))=(2:ℝ)^(u-k) := by
      exact_mod_cast Nat.sum_range_choose (u-k)
    have hku : k≤u := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [hB,←pow_add,show k+(u-k)=u by omega]
  rw [Finset.sum_congr rfl hRow]
  simp [nsmul_eq_mul]

private theorem off_thin_positive_fork_clock_term (u : ℕ) (S : ℝ) :
    (((u+1:ℕ):ℝ)*2^u)*S^(u+1)/((u+1).factorial:ℝ) =
      S*((2*S)^u/(u.factorial:ℝ)) := by
  have hU : (0:ℝ)<((u+1:ℕ):ℝ) := by positivity
  have hFac : (0:ℝ)<(u.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos u
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ,mul_pow]
  field_simp [hFac.ne',hU.ne']
  ring

/-- The whole positive fork clock uses only the single common
horizon exponential. This bounds absolute pricing errors without
altering the sign-summed leading rectangle. -/
theorem off_thin_positive_fork_clock_le (J : ℕ) (S : ℝ) (hS : 0≤S) :
    (∑ u∈range J,
      (∑ k∈range (u+1),∑ a∈range (u-k+1),
        (2:ℝ)^k*((u-k).choose a:ℝ))*S^(u+1)/((u+1).factorial:ℝ)) ≤
      S*Real.exp (2*S) := by
  simp_rw [off_thin_positive_fork_layout_count,←Nat.cast_succ,
    off_thin_positive_fork_clock_term,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) hS

#print axioms off_thin_positive_fork_layout_count
#print axioms off_thin_positive_fork_clock_le

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
