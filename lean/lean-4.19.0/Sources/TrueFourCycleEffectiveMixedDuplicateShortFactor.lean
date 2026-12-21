module

public import TrueFourCycleEffectiveDuplicateOccupiedLongArms
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

theorem effective_duplicate_nonempty_finite_factor {X : ℝ} (hX : 0≤X) (hhalf : X≤1/2)
    (m : ℕ) :
    (∑ k ∈ range m, X^(k+1)/(((k+1).factorial:ℝ)^2))≤2*X := by
  have hTerm (k : ℕ) : X^(k+1)/(((k+1).factorial:ℝ)^2) ≤ X*(1/2:ℝ)^k := by
    have hF : (1:ℝ)≤((k+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (k+1)
    have hF₂ : (1:ℝ)≤((k+1).factorial:ℝ)^2 := by nlinarith
    calc
      _ ≤ X^(k+1)/1 := div_le_div_of_nonneg_left (pow_nonneg hX _) (by norm_num) hF₂
      _ = X*X^k := by rw [div_one,pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX hhalf _) hX
  have hSum (j : ℕ) : (∑ k ∈ range j,(1/2:ℝ)^k)=2*(1-(1/2:ℝ)^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      ring
  calc
    _ ≤ ∑ k ∈ range m,X*(1/2:ℝ)^k := Finset.sum_le_sum (fun k _=>hTerm k)
    _ = X*(2*(1-(1/2:ℝ)^m)) := by rw [←Finset.mul_sum,hSum]
    _ ≤ 2*X := by nlinarith [mul_nonneg hX (pow_nonneg (by norm_num : (0:ℝ)≤1/2) m)]

#print axioms effective_duplicate_nonempty_finite_factor
end
end JSP960.TrueFourCycle

