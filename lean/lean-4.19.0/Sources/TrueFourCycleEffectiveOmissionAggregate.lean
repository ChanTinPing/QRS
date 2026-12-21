module

public import TrueFourCycleEffectiveOmissionPerturbation
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

/-- Physical omission factors may depend arbitrarily on the path word
and on its sign. They pay at most 2 m ε times the positive total
unperturbed mass. This is the aggregate remainder, never a multiplicative
bound on the already-cancelled signed Cox/Dyson sum. -/
theorem effective_signed_sum_omission_error {P I : Type*} [Fintype P] [DecidableEq I]
    (S : P→Finset I) (f g : P→I→ℝ) (w : P→ℝ) (m : ℕ)
    {ε : ℝ} (hε : 0≤ε) (hSmall : (m:ℝ)*ε≤1/2)
    (hSize : ∀ p,(S p).card ≤ m) (hApprox : ∀ p i,|f p i-g p i|≤ε*|g p i|) :
    |(∑ p,w p*(∏ i∈S p,f p i))-(∑ p,w p*(∏ i∈S p,g p i))| ≤
      (2*(m:ℝ)*ε)*(∑ p,|w p| *(∏ i∈S p,|g p i|)) := by
  rw [←sum_sub_distrib]
  simp_rw [←mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p,(2*(m:ℝ)*ε)*(|w p| *(∏ i∈S p,|g p i|)) := by
      apply sum_le_sum
      intro p _
      let k : ℕ := (S p).card
      have hk : (k:ℝ) ≤ m := by exact_mod_cast hSize p
      have hS : (k:ℝ)*ε≤1/2 := (mul_le_mul_of_nonneg_right hk hε).trans hSmall
      have hp := effective_relative_product_error (S p) (f p) (g p) hε (hApprox p)
      have hB := effective_small_product_exponent (m:=k) hε hS
      have hU : 0≤(∏ i∈S p,|g p i|) := prod_nonneg (fun _ _=>abs_nonneg _)
      have ht : ((1+ε)^k-1)≤2*(m:ℝ)*ε :=
        hB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) hε)
      rw [abs_mul]
      calc
        _ ≤ |w p| * (((1+ε)^k-1)*(∏ i∈S p,|g p i|)) :=
          mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        _ ≤ |w p| * ((2*(m:ℝ)*ε)*(∏ i∈S p,|g p i|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hU) (abs_nonneg _)
        _ = _ := by ring
    _ = _ := (mul_sum _ _ _).symm

#print axioms effective_signed_sum_omission_error
end
end JSP960.TrueFourCycle
