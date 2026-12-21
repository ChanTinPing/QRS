module

public import BookPrivateCavityWheelHorizon
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Asymptotics
open scoped BigOperators

theorem eventually_wheel_polynomial_budget
    (R : ℕ) {a K q : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hq : 0 ≤ q) :
    ∀ᶠ x : ℝ in atTop, ∀ M d δ L : ℝ,
      x^a ≤ M → x^a ≤ d → 0 ≤ δ → δ ≤ x^(-a) → 0 ≤ L → L ≤ K*Real.log x →
      ∀ r ≤ R,
        wheelLinearConstant r M d δ * L ≤ x^(-a/4)/4 ∧
        8*wheelQuadraticConstant r*L*(q*Real.log x) ≤ d*(x^(-a/4))^2 := by
  let P (r : ℕ) (x : ℝ) := ∀ M d δ L : ℝ,
      x^a ≤ M → x^a ≤ d → 0 ≤ δ → δ ≤ x^(-a) → 0 ≤ L → L ≤ K*Real.log x →
        wheelLinearConstant r M d δ * L ≤ x^(-a/4)/4 ∧
        8*wheelQuadraticConstant r*L*(q*Real.log x) ≤ d*(x^(-a/4))^2
  have hSingle (r : ℕ) : ∀ᶠ x : ℝ in atTop, P r x := by
    let b : ℝ := (2*(r+3):ℕ)
    let B : ℝ := 4*(5*b^2+4*b)
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hB : 0 ≤ B := by unfold B; positivity
    have hA : 0 ≤ wheelQuadraticConstant r := by
      unfold wheelQuadraticConstant normalizedWheelJump
      positivity
    have hlinear := (IsLittleO.const_mul_left (isLittleO_log_rpow_atTop (show 0 < (3*a/4) by linarith)) (B*K)).bound (show (0:ℝ)<1/4 by norm_num)
    have hquad := (IsLittleO.const_mul_left (isLittleO_log_rpow_rpow_atTop (2:ℝ) (show 0 < a/2 by linarith))
      (8*wheelQuadraticConstant r*K*q)).bound (show (0:ℝ)<1 by norm_num)
    filter_upwards [hlinear,hquad,eventually_ge_atTop (1:ℝ)] with x hlin hquad hx M d δ L hM hd hδ hδx hL hLK
    have hxp : 0 < x := by linarith
    have hxap : 0 < x^a := Real.rpow_pos_of_pos hxp _
    have hxan : 0 ≤ x^(-a) := (Real.rpow_pos_of_pos hxp _).le
    have hxlog : 0 ≤ Real.log x := Real.log_nonneg hx
    have h1 : 1/M ≤ x^(-a) := by
      rw [Real.rpow_neg hxp.le,← one_div]
      exact div_le_div_of_nonneg_left (by norm_num) hxap hM
    have h2 : 1/d ≤ x^(-a) := by
      rw [Real.rpow_neg hxp.le,← one_div]
      exact div_le_div_of_nonneg_left (by norm_num) hxap hd
    have hlinC : wheelLinearConstant r M d δ ≤ B*x^(-a) := by
      have hM' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3*b^2 by positivity)
      have hD' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*b^2 by positivity)
      have hΔ' := mul_le_mul_of_nonneg_left hδx (show 0 ≤ 4*b by positivity)
      change 4*(3*b^2/M+4*b*δ+2*b^2/d) ≤ 4*(5*b^2+4*b)*x^(-a)
      simp only [div_eq_mul_inv,one_mul] at hM' hD' ⊢
      nlinarith only [hM',hD',hΔ']
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hlin hquad
    rw [Real.rpow_two] at hquad
    constructor
    · calc
        _ ≤ (B*x^(-a))*L := mul_le_mul_of_nonneg_right hlinC hL
        _ ≤ (B*x^(-a))*(K*Real.log x) := mul_le_mul_of_nonneg_left hLK (by positivity)
        _ = (B*K*Real.log x)*x^(-a) := by ring
        _ ≤ (1/4)*x^(3*a/4)*x^(-a) := mul_le_mul_of_nonneg_right hlin hxan
        _ = x^(-a/4)/4 := by
          rw [mul_assoc,← Real.rpow_add hxp,show 3*a/4 + -a = -a/4 by ring]; ring
    · calc
        _ ≤ 8*wheelQuadraticConstant r*(K*Real.log x)*(q*Real.log x) := by
          have hm := mul_le_mul_of_nonneg_left hLK (show 0 ≤ 8*wheelQuadraticConstant r by positivity)
          exact mul_le_mul_of_nonneg_right hm (by positivity)
        _ = (8*wheelQuadraticConstant r*K*q)*(Real.log x)^2 := by ring
        _ ≤ x^(a/2) := by simpa using hquad
        _ = x^a*(x^(-a/4))^2 := by
          rw [← Real.rpow_natCast,← Real.rpow_mul hxp.le,← Real.rpow_add hxp]
          congr 1
          norm_num
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  have hAll := (eventually_all_finset (Finset.range (R+1)) (p:=P)).mpr (fun r _ => hSingle r)
  filter_upwards [hAll] with x hx M d δ L hM hd hδ hδx hL hLK r hr
  exact hx r (Finset.mem_range.mpr (by omega)) M d δ L hM hd hδ hδx hL hLK

end JSP960.BookPrivateCavity

