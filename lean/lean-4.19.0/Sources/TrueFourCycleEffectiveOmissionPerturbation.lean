module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

/-- Path-dependent per-occurrence cavity omissions are paid against
the positive unperturbed product, including zero factors. This is not
a perturbation inequality relative to a signed cancellation. -/
theorem effective_relative_product_error {I : Type*} [DecidableEq I]
    (S : Finset I) (f g : I→ℝ) {ε : ℝ} (hε : 0≤ε)
    (h : ∀ i,|f i-g i|≤ε*|g i|) :
    |(∏ i∈S,f i)-(∏ i∈S,g i)| ≤ ((1+ε)^S.card-1)*(∏ i∈S,|g i|) := by
  have hF (i : I) : |f i|≤(1+ε)*|g i| := by
    calc
      _ = |(f i-g i)+g i| := by ring_nf
      _ ≤ |f i-g i|+|g i| := abs_add_le _ _
      _ ≤ (1+ε)*|g i| := by linarith [h i]
  have hProd (U : Finset I) : |∏ i∈U,f i|≤(1+ε)^U.card*(∏ i∈U,|g i|) := by
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ i∈U,(1+ε)*|g i| := prod_le_prod₀ (fun _ _=>abs_nonneg _) (fun i _=>hF i)
      _ = _ := by rw [prod_mul_distrib,prod_const]
  induction S using Finset.induction_on with
  | empty => norm_num
  | insert a S ha ih =>
    rw [prod_insert ha,prod_insert ha,prod_insert ha,card_insert_of_notMem ha]
    let F := ∏ i∈S,f i
    let G := ∏ i∈S,g i
    let U := ∏ i∈S,|g i|
    change |f a*F-g a*G|≤((1+ε)^(S.card+1)-1)*(|g a| *U)
    rw [show f a*F-g a*G=(f a-g a)*F+g a*(F-G) by ring]
    calc
      _ ≤ |(f a-g a)*F|+|g a*(F-G)| := abs_add_le _ _
      _ ≤ (ε*|g a|)*((1+ε)^S.card*U)+|g a| *(((1+ε)^S.card-1)*U) := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul (h a) (hProd S) (abs_nonneg _) (mul_nonneg hε (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left ih (abs_nonneg _))
      _ = _ := by rw [pow_succ]; ring

theorem effective_small_product_exponent {ε : ℝ} {m : ℕ} (hε : 0≤ε)
    (hSmall : (m:ℝ)*ε≤1/2) :
    (1+ε)^m-1≤2*(m:ℝ)*ε := by
  have hPos : (0:ℝ) ≤ (m:ℝ)*ε := mul_nonneg (Nat.cast_nonneg _) hε
  calc
    _ ≤ (Real.exp ε)^m-1 := sub_le_sub_right
      (pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp ε) _) _
    _ = Real.exp ((m:ℝ)*ε)-1 := by rw [Real.exp_natCast_mul]
    _ ≤ 1/(1-(m:ℝ)*ε)-1 := sub_le_sub_right
      (Real.exp_bound_div_one_sub_of_interval hPos (by linarith)) _
    _ ≤ _ := by
      have hh : 0<1-(m:ℝ)*ε := by linarith
      have H : 1 / (1-(m:ℝ)*ε) ≤ 1 + 2*(m:ℝ)*ε := by
        apply (div_le_iff₀ hh).mpr
        nlinarith [mul_nonneg hPos (show 0≤1-2*((m:ℝ)*ε) by linarith)]
      linarith

#print axioms effective_relative_product_error
#print axioms effective_small_product_exponent
end
end JSP960.TrueFourCycle
