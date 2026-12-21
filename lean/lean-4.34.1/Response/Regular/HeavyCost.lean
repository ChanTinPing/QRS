module

public import Response.Regular.FineBalance
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

theorem heavy_cost {k x y z : ℝ} (hk : 0 < k) (hl : 2*(log (1000000000:ℝ)+1) ≤ log k)
    (hy : 0 < y) (cap : y ≤ 8/k^2) (heavy : (1/10^7)/k < z)
    (move : z ≤ x + (1/10^15)/k) :
    (1/10^12)*log k ≤ k*cost x y / 64 := by
  have l : 0 ≤ log k := by linarith only [hl,log_nonneg (by norm_num : (1:ℝ) ≤ 1000000000)]
  have g : (1/10^8)/k ≤ x := by
    have w : (1/10^8)/k + (1/10^15)/k ≤ (1/10^7)/k := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hk.le
    linarith only [w,heavy,move]
  have p : 0 < x := lt_of_lt_of_le (by positivity) g
  rw [div_le_iff₀ hk] at g
  rw [le_div_iff₀ (by positivity)] at cap
  have ratio : k/(1000000000:ℝ) ≤ x/y := by
    rw [div_le_div_iff₀ (by positivity) hy]
    apply le_of_mul_le_mul_right _ hk
    linarith only [g,cap]
  have w := log_le_log (by positivity) ratio
  rw [log_div hk.ne' (by positivity)] at w
  have l' : log k/2 + 1 ≤ log (x/y) := by
    refine le_trans ?_ w
    exact (show ∀ a b : ℝ, 2*(a+1) ≤ b → b/2+1 ≤ b-a from by intros; linarith) _ _ hl
  have e : x*(log k/2) ≤ cost x y := by
    unfold cost
    linarith only [hy,mul_le_mul_of_nonneg_left l' p.le]
  linarith only [mul_le_mul_of_nonneg_left e hk.le,mul_le_mul_of_nonneg_right g l,l]

end Response.Regular
