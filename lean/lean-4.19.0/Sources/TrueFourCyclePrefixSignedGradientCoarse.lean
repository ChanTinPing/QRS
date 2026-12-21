module

public import TrueFourCyclePrefixSignedGradientStability
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The marginal remainder needs only power-saving relative square control. -/
theorem signedGradient_coarse_scale (W : V → V → ℝ) (u v : V)
    {δ C N H r : ℝ} (hδ : 0 ≤ δ) (hC : 1 ≤ C) (hN : 1 ≤ N) (hH : 1 ≤ H)
    (hr : 0 ≤ r) (hrC : r*H ≤ C)
    (hd : ∀ a, W a a = 0) (hEntry : ∀ a b, |W a b| ≤ 2)
    (hRow : ∑ a, |W u a| ≤ C*N*H)
    (hDiag : ∀ a, |signedSquare W a a| ≤ C*N*H)
    (hOff : ∀ a ≠ v, |signedSquare W a v| ≤ δ*H^2) :
    |signedGradient (fun a b => r*W a b) u v| ≤
      C^4*N*(δ+14/H^2) := by
  have hHp : 0 < H := by linarith
  have hCp : 0 ≤ C := by linarith
  have hNp : 0 ≤ N := by linarith
  have hH0 := hHp.le
  have hG := signedGradient_bound W u v (show (0:ℝ)≤2 by norm_num)
    (mul_nonneg hδ (sq_nonneg H)) hd hEntry hRow hDiag hOff
  have H1 : 1 ≤ C*N*H := by
    calc
      1 = 1*1*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul hC hN (by norm_num) hCp) hH (by norm_num) (by positivity)
  have hG' : |signedGradient W u v| ≤ C*N*(δ*H^3+14*H) := by nlinarith only [hG,H1]
  have hR : r^3*H^3 ≤ C^3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hr hH0) hrC 3
  rw [signedGradient_scale,abs_mul,abs_of_nonneg (pow_nonneg hr 3)]
  calc
    _ ≤ r^3*(C*N*(δ*H^3+14*H)) := mul_le_mul_of_nonneg_left hG' (pow_nonneg hr 3)
    _ = (r^3*H^3)*(C*N*(δ+14/H^2)) := by field_simp [hHp.ne']; ring
    _ ≤ C^3*(C*N*(δ+14/H^2)) := mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ := by ring

#print axioms signedGradient_coarse_scale
end
end JSP960.TrueFourCycle
