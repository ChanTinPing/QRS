module

public import TrueFourCycleIndependentOffNativeMultipleRepeatDisjointStoppedOne
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle
open scoped Classical BigOperators
noncomputable section

theorem off_native_multi_disjoint_clock_sum (J : ℕ) (x : ℝ) (hx : 0≤x) :
    (∑ u∈range (J+1),∑ k∈range (u+1),∑ a∈range (u-k+1),
      (2:ℝ)^(u+1)*((u-k).choose a:ℝ)*(x^u/(u.factorial:ℝ))) ≤
      2*((J:ℝ)+1)*Real.exp (4*x) := by
  have hEach (u k : ℕ) :
      (∑ a∈range (u-k+1),(2:ℝ)^(u+1)*((u-k).choose a:ℝ)*(x^u/(u.factorial:ℝ))) ≤
        2*((4*x)^u/(u.factorial:ℝ)) := by
    have hBin : (∑ a∈range (u-k+1),((u-k).choose a:ℝ))=(2:ℝ)^(u-k) := by
      exact_mod_cast Nat.sum_range_choose (u-k)
    calc
      _ = (2:ℝ)^(u+1)*(2:ℝ)^(u-k)*(x^u/(u.factorial:ℝ)) := by
        rw [←hBin,Finset.mul_sum,Finset.sum_mul]
      _ ≤ (2:ℝ)^(u+1)*(2:ℝ)^u*(x^u/(u.factorial:ℝ)) := by
        gcongr
        · norm_num
        · exact Nat.sub_le _ _
      _ = _ := by
        have hPow : (4:ℝ)^u = (2:ℝ)^u*2^u := by rw [show (4:ℝ)=2*2 by norm_num,mul_pow]
        rw [pow_succ,mul_pow,hPow]
        ring
  calc
    _ ≤ ∑ u∈range (J+1),((J:ℝ)+1)*(2*((4*x)^u/(u.factorial:ℝ))) := by
      apply sum_le_sum
      intro u hu
      refine (sum_le_sum fun k _=>hEach u k).trans ?_
      rw [sum_const,card_range,nsmul_eq_mul]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hu))) (by positivity)
    _ = (2*((J:ℝ)+1))*(∑ u∈range (J+1),(4*x)^u/(u.factorial:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
