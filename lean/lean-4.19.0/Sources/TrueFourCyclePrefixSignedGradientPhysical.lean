module

public import TrueFourCyclePrefixSignedGradient
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem signedGradient_thin_scale (W : V → V → ℝ) (u v : V)
    {P C N H r : ℝ} (hC : 1 ≤ C) (hN : 1 ≤ N) (hH : 1 ≤ H) (hP : 0 ≤ P)
    (hr : 0 ≤ r) (hrC : r * H ≤ C)
    (hd : ∀ a, W a a = 0) (hEntry : ∀ a b, |W a b| ≤ 1)
    (hRow : ∑ a, |W u a| ≤ C * N * H)
    (hDiag : ∀ a, |signedSquare W a a| ≤ C * N * H)
    (hOff : ∀ a ≠ v, |signedSquare W a v| ≤ P * H) :
    |signedGradient (fun a b => r * W a b) u v| ≤
      C^4 * (P+4) * N / H := by
  have hHp : 0 < H := by linarith
  have hCp : 0 ≤ C := by linarith
  have hNp : 0 ≤ N := by linarith
  have hH0 := hHp.le
  have hB : (0:ℝ) ≤ 1 := by norm_num
  have hG := signedGradient_bound W u v hB (mul_nonneg hP hH0) hd
    hEntry hRow hDiag hOff
  have H1 : 1 ≤ C*N*H^2 := by
    calc
      1 = 1*1*1^2 := by norm_num
      _ ≤ _ := mul_le_mul
        (mul_le_mul hC hN (by norm_num) hCp)
        (pow_le_pow_left₀ (by norm_num) hH 2) (by norm_num) (by positivity)
  have H2 : C*N*H ≤ C*N*H^2 := by
    rw [pow_two, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hH
  have hG' : |signedGradient W u v| ≤ C*(P+4)*N*H^2 := by
    nlinarith only [hG,H1,H2]
  rw [signedGradient_scale,abs_mul,abs_of_nonneg (pow_nonneg hr 3)]
  apply (le_div_iff₀ hHp).2
  calc
    (r^3 * |signedGradient W u v|)*H ≤ (r^3 * (C*(P+4)*N*H^2))*H :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG' (pow_nonneg hr 3)) hH0
    _ = (r*H)^3*(C*(P+4)*N) := by ring
    _ ≤ C^3*(C*(P+4)*N) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hr hH0) hrC 3) (by positivity)
    _ = _ := by ring

#print axioms signedGradient_thin_scale
end
end JSP960.TrueFourCycle
