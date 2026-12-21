module

public import CriticalQueryTrueResidualForestNormalizer
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- Centered one-child subtree message. -/
def forestMessage (H : Finset X) (w : X → ℝ) (P : X → X → ℝ) (psi : X → ℝ) (x : X) : ℝ :=
  forestExpect H (P x) psi / forestExpect H w psi - 1

theorem forest_expect_stationary (H : Finset X) (w : X → ℝ) (P : X → X → ℝ) (psi : X → ℝ)
    (hstat : ∀ y ∈ H, ∑ x ∈ H, w x * P x y = w y) :
    forestExpect H w (fun x => forestExpect H (P x) psi) = forestExpect H w psi := by
  unfold forestExpect
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  simp only [← mul_assoc, ← sum_mul, hstat y hy]

theorem forest_message_mean_zero (H : Finset X) (w : X → ℝ) (P : X → X → ℝ) (psi : X → ℝ)
    (hw : ∑ x ∈ H, w x = 1) (hstat : ∀ y ∈ H, ∑ x ∈ H, w x * P x y = w y)
    (hz : forestExpect H w psi ≠ 0) :
    forestExpect H w (forestMessage H w P psi) = 0 := by
  have he := forest_expect_stationary H w P psi hstat
  unfold forestExpect at he ⊢
  simp only [forestMessage, mul_sub, mul_one, sum_sub_distrib, hw, ← mul_div_assoc, ← sum_div]
  unfold forestExpect
  dsimp only at he
  unfold forestExpect at hz
  rw [he, div_self hz, sub_self]

theorem forest_message_centered_kernel (H : Finset X) (w : X → ℝ) (P : X → X → ℝ)
    (psi : X → ℝ) (x : X) (hz : forestExpect H w psi ≠ 0) :
    forestMessage H w P psi x =
      (∑ y ∈ H, (P x y - w y) * psi y) / forestExpect H w psi := by
  unfold forestMessage
  have he : (∑ y ∈ H, (P x y - w y) * psi y) =
      forestExpect H (P x) psi - forestExpect H w psi := by
    simp [forestExpect, sub_mul, sum_sub_distrib]
  rw [he, sub_div, div_self hz]

end
end JSP960.CriticalQuery.FixedSample
