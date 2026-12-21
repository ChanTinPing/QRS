module

public import SATTaggedTangent
public import SATTaggedCombined
@[expose] public section

/-! Keep the initial two moments and the first half-adjacent product
before paying individual tangent prices for all remaining rows. -/
noncomputable section
namespace Response.SATSign.Tagged
open Finset

theorem regular_row {p q H : ℝ} (hH : 0.1416008 ≤ H) :
    cost (1000/47) 0 p q 0 ≤ cell H 0.047 p p ((1-p)*q) ((1-p)*q) 1 := by
  unfold cost cell
  simp only [show (0.047:ℝ) = 47/1000 by norm_num,div_div_eq_mul_div]
  linarith only [mul_le_mul_of_nonneg_right hH (sq_nonneg p)]

set_option maxHeartbeats 1400000 in
theorem early_rows {p₁ p₂ p₃ q₁ q₂ q₃ H a b A B : ℝ}
    (hH : 0.1416008 ≤ H)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃) (hp₃' : p₃ ≤ 1)
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hq₃ : 0 ≤ q₃)
    (ha : 0 ≤ a) (ha' : a ≤ p₁) (hA : p₁ ≤ A) (hA' : A ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ p₂) (hB : p₂ ≤ B) (hB' : B ≤ 1) :
    0.1416008*p₁*(1+p₂) + (1-A)*(1+b)*q₁ + (1-B)*a*q₂ +
      cost (4000/141) b p₃ q₃ ((1-B)*q₂) ≤
    cell H 0.047 1 p₁ 0 ((1-p₁)*q₁) 0 +
    cell H 0.047 p₁ p₂ ((1-p₁)*q₁) ((1-p₂)*q₂) (1/2) +
    cell H 0.047 p₂ p₃ ((1-p₂)*q₂) ((1-p₃)*q₃) (2/3)/2 +
    cell H 0.047 p₃ p₃ ((1-p₃)*q₃) ((1-p₃)*q₃) 1 := by
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul (sub_le_sub_left hA 1) (add_le_add (le_refl (1:ℝ)) hb')
      (by positivity) (sub_nonneg.mpr (hA.trans hA'))) hq₁
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul (sub_le_sub_left hB 1) ha' ha (sub_nonneg.mpr (hB.trans hB'))) hq₂
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hB 1) hq₂) hp₃
  have h₄ := pow_le_pow_left₀ (sub_nonneg.mpr hB')
    (sub_le_sub_left hB 1) 2
  have h₅ := mul_le_mul_of_nonneg_right h₄ (sq_nonneg q₂)
  have h₆ := mul_le_mul_of_nonneg_right hb'
    (show 0 ≤ 0.1416008*p₃+(1-p₃)*q₃ from
      add_nonneg (by positivity) (mul_nonneg (sub_nonneg.2 hp₃') hq₃))
  have h₇ := mul_le_mul_of_nonneg_right hH
    (show 0 ≤ p₁*(1+p₂) + p₃^2 + p₂*p₃/2 by positivity)
  unfold cost cell
  simp only [show (0.047:ℝ) = 47/1000 by norm_num,div_div_eq_mul_div]
  linarith only [h₁,h₂,h₃,h₅,h₆,h₇]

#print axioms early_rows
end Response.SATSign.Tagged