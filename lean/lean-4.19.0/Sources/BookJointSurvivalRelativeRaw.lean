module

public import BookJointSurvivalTrackerAssembly
public import BookJointSurvivalRealInput
@[expose] public section

/-! Relative normalization of the global raw depth, whose number of
starting physical candidates is different from the number of roots. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity
open scoped BigOperators

theorem raw_many_starts_relative {q L B N : ℝ} (hq : 0 < q) (hN : 0 ≤ N)
    (hqL : 1 ≤ q*L) (r s : ℕ) (hr : 0 < r)
    (hSmall : B^2 ≤ (s+1 : ℝ)/2) :
    N*B^(2*s)/(((2*s).factorial:ℝ)*q^r) ≤ N*L^r*(1/2:ℝ)^s := by
  have hm := relative_raw_depth_factorial_bound hq hqL r s hSmall
  have hR : (0:ℝ) < r := by exact_mod_cast hr
  have hRatio : 0 ≤ N/(r:ℝ) := div_nonneg hN hR.le
  have h := mul_le_mul_of_nonneg_left hm hRatio
  have hEq : (N/(r:ℝ))*(r:ℝ) = N := div_mul_cancel₀ N hR.ne'
  have hL : (N/(r:ℝ))*((r:ℝ)*B^(2*s)/(((2*s).factorial:ℝ)*q^r)) =
      N*B^(2*s)/(((2*s).factorial:ℝ)*q^r) := by
    rw [← mul_div_assoc,← mul_assoc,hEq]
  have hR' : (N/(r:ℝ))*((r:ℝ)*L^r*(1/2:ℝ)^s) = N*L^r*(1/2:ℝ)^s := by
    rw [← mul_assoc,←mul_assoc,hEq]
  rwa [hL,hR'] at h

theorem benchmark_recip_le {d : ℝ} (hd : 0 ≤ d) :
    1 ≤ benchmark d 1 * (1+2*d) := by
  have hR : 1 ≤ 1+2*d := by linarith
  have ht : 0 < Real.sqrt (1+2*d) := Real.sqrt_pos.2 (by linarith)
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 1+2*d by linarith)
  have hS : 1 ≤ Real.sqrt (1+2*d) := Real.one_le_sqrt.mpr hR
  have he : benchmark d 1 = (Real.sqrt (1+2*d))⁻¹ := by simp [benchmark]
  calc
    1 ≤ Real.sqrt (1+2*d) := hS
    _ = (Real.sqrt (1+2*d))⁻¹ * (Real.sqrt (1+2*d))^2 := by
      rw [pow_two,← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
    _ = _ := by rw [h,he]

theorem benchmark_density_le_nominal {n p : ℝ} (hn : 0 < n) :
    p*benchmark (n*p^2) 1 ≤ (Real.sqrt (2*n))⁻¹ := by
  simpa only [benchmark,mul_one,mul_assoc] using nominal_density_upper (p := p) hn

end JSP960.BookJointSurvival.Timeline

