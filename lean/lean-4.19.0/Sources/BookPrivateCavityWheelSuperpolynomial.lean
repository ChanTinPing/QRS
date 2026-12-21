module

public import BookPrivateCavityWheelAsymptotic
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Asymptotics

/-- Any fixed power of the logarithm can be paid in the wheel failure
exponent: this covers errors much smaller than all fixed inverse
powers, as needed when the subsequent query is itself rare. -/
theorem eventually_wheel_superpolynomial_budget
    (R p : ℕ) {a K q : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hq : 0 ≤ q) :
    ∀ᶠ x : ℝ in atTop, ∀ d L : ℝ, x^a ≤ d → 0 ≤ L → L ≤ K*Real.log x →
      ∀ r ≤ R, 8*wheelQuadraticConstant r*L*((q*(Real.log x)^p)*Real.log x) ≤
        d*(x^(-a/4))^2 := by
  let P (r : ℕ) (x : ℝ) := ∀ d L : ℝ, x^a ≤ d → 0 ≤ L → L ≤ K*Real.log x →
    8*wheelQuadraticConstant r*L*((q*(Real.log x)^p)*Real.log x) ≤ d*(x^(-a/4))^2
  have hSingle (r : ℕ) : ∀ᶠ x : ℝ in atTop, P r x := by
    have hA : 0 ≤ wheelQuadraticConstant r := by
      unfold wheelQuadraticConstant normalizedWheelJump
      positivity
    have hquad := (IsLittleO.const_mul_left
      (isLittleO_log_rpow_rpow_atTop ((p+2:ℕ):ℝ) (show 0 < a/2 by linarith))
      (8*wheelQuadraticConstant r*K*q)).bound (show (0:ℝ)<1 by norm_num)
    filter_upwards [hquad,eventually_ge_atTop (1:ℝ)] with x hquad hx d L hd hL hLK
    have hx0 : 0 < x := by linarith
    have hxlog : 0 ≤ Real.log x := Real.log_nonneg hx
    rw [Real.rpow_natCast,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
      one_mul] at hquad
    calc
      _ ≤ 8*wheelQuadraticConstant r*(K*Real.log x)*((q*(Real.log x)^p)*Real.log x) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLK (show 0 ≤ 8*wheelQuadraticConstant r by positivity))
          (by positivity)
      _ = (8*wheelQuadraticConstant r*K*q)*(Real.log x)^(p+2) := by rw [pow_add]; ring
      _ ≤ x^(a/2) := hquad
      _ = x^a*(x^(-a/4))^2 := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hx0.le,← Real.rpow_add hx0]
        congr 1
        norm_num
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  have hAll := (Filter.eventually_all_finset (Finset.range (R+1)) (p:=P)).mpr fun r _ => hSingle r
  filter_upwards [hAll] with x hx d L hd hL hLK r hr
  exact hx r (Finset.mem_range.mpr (by omega)) d L hd hL hLK

end JSP960.BookPrivateCavity

