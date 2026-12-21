module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
namespace Response.ER.Balance
theorem rescale {s w M b : ℕ} {y z : ℝ} (hy : 0 ≤ y) (hM : M * y ≤ z)
    (hop : s * ((2^b+1)/2)^2 ≤ w * M^2) :
    (s:ℝ) * (2^b * y)^2 ≤ (w:ℝ) * (2*z)^2 := by
  have ht2 : (2:ℝ)^b ≤ 2 * (((2^b+1)/2:ℕ):ℝ) := by
    exact_mod_cast (show 2^b ≤ 2 * ((2^b+1)/2 : ℕ) by omega)
  calc
    _ ≤ (s:ℝ) * (2 * (((2^b+1)/2:ℕ):ℝ) * y)^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right ht2 hy) _) (by positivity)
    _ = ((s:ℝ) * (((2^b+1)/2:ℕ):ℝ)^2) * (2*y)^2 := by ring
    _ ≤ ((w:ℝ) * (M:ℝ)^2) * (2*y)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast hop
    _ = w * (2 * ((M:ℝ) * y))^2 := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hM (by norm_num)) _) (by positivity)
end Response.ER.Balance
