module

public import TrueFourCyclePrefixSignedGradientPhysical
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [Fintype V]

/-- Entrywise perturbations proportional to the sparsity envelope cost δ times
the *two-step* envelope rather than δ times the row degree. -/
theorem signedSquare_perturbation (W A E : V → V → ℝ) (u v : V)
    {δ C Q : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (he : ∀ x y, 0 ≤ E x y)
    (hw : ∀ x y, |W x y| ≤ C * E x y)
    (ha : ∀ x y, |A x y| ≤ C * E x y)
    (heps : ∀ x y, |W x y - A x y| ≤ δ * E x y)
    (hQ : ∑ x, E u x * E x v ≤ Q) :
    |signedSquare W u v - signedSquare A u v| ≤ 2 * δ * C * Q := by
  classical
  unfold signedSquare
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ x, |W u x * W x v - A u x * A x v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (2*δ*C)*(E u x*E x v) := by
      apply sum_le_sum
      intro x _
      rw [show W u x * W x v - A u x * A x v =
        (W u x - A u x) * W x v + A u x * (W x v - A x v) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      calc
        _ ≤ (δ*E u x)*(C*E x v)+(C*E u x)*(δ*E x v) :=
          add_le_add
            (mul_le_mul (heps _ _) (hw _ _) (abs_nonneg _) (mul_nonneg hδ (he _ _)))
            (mul_le_mul (ha _ _) (heps _ _) (abs_nonneg _) (mul_nonneg hC (he _ _)))
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hQ (by positivity)

#print axioms signedSquare_perturbation
end
end JSP960.TrueFourCycle
