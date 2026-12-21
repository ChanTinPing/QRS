module

public import CriticalQueryTrueResidualForestProductTaylor
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {I X : Type*} [DecidableEq I]

/-- Mean normalization of a product of small branch messages. The pointwise
smallness controls the remainder coefficient; weighted L² controls its size. -/
theorem forest_product_mean (s : Finset I) (H : Finset X) (w : X → ℝ) (u : I → X → ℝ)
    (b : ℝ) (hw : ∀ x ∈ H, 0 ≤ w x) (hw1 : ∑ x ∈ H, w x = 1)
    (hb : ∀ x ∈ H, ∑ i ∈ s, |u i x| ≤ b) :
    |(∑ x ∈ H, w x * ∏ i ∈ s, (1+u i x)) - 1 -
      (∑ x ∈ H, w x * ∑ i ∈ s, u i x)| ≤
      Real.exp b * (∑ i ∈ s, Real.sqrt (∑ x ∈ H, w x * (u i x)^2))^2 := by
  classical
  let f := fun i x => Real.sqrt (w x) * |u i x|
  have hf : ∀ i, (∑ x ∈ H, (f i x)^2) = ∑ x ∈ H, w x * (u i x)^2 := by
    intro i
    apply sum_congr rfl
    intro x hx
    simp [f, mul_pow, Real.sq_sqrt (hw x hx), sq_abs]
  have hCS : (∑ x ∈ H, w x * (∑ i ∈ s, |u i x|)^2) ≤
      (∑ i ∈ s, Real.sqrt (∑ x ∈ H, w x * (u i x)^2))^2 := by
    have hL : (∑ x ∈ H, w x * (∑ i ∈ s, |u i x|)^2) =
        ∑ x ∈ H, (∑ i ∈ s, f i x)^2 := by
      apply sum_congr rfl
      intro x hx
      simp [f, ← mul_sum, mul_pow, Real.sq_sqrt (hw x hx)]
    rw [hL]
    simp only [pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    simpa only [hf, ← pow_two] using Real.sum_mul_le_sqrt_mul_sqrt H (f j) (f i)
  have hEq : (∑ x ∈ H, w x * ∏ i ∈ s, (1+u i x)) - 1 -
      (∑ x ∈ H, w x * ∑ i ∈ s, u i x) =
      ∑ x ∈ H, w x * ((∏ i ∈ s, (1+u i x))-1-(∑ i ∈ s, u i x)) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hw1]
  rw [hEq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ H, w x * (Real.exp b * (∑ i ∈ s, |u i x|)^2) := by
      apply sum_le_sum
      intro x hx
      rw [abs_mul, abs_of_nonneg (hw x hx)]
      exact mul_le_mul_of_nonneg_left ((forest_product_taylor_abs s (fun i => u i x)).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hb x hx)) (sq_nonneg _))) (hw x hx)
    _ = Real.exp b * (∑ x ∈ H, w x * (∑ i ∈ s, |u i x|)^2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hCS (Real.exp_nonneg _)

end
end JSP960.CriticalQuery.FixedSample
