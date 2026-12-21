module

public import CriticalQueryTrueResidualActualResidualDegreeRMS
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- Convenient actual late-hole exponents in sample scale r≈sqrt(n).
The fourth-power overlap is paid below 3.18, leaving room before the
forest hom-normalizer window at a cut r^0.79. -/
theorem residual_late_rms_ledger_079
    (r K A Boff B Δ V : ℝ) (hr : 1≤r)
    (hK0 : 0≤K) (hK : K≤r^(79/100:ℝ))
    (hA0 : 0≤A) (hA : A≤r^(201/100:ℝ))
    (hBoff0 : 0≤Boff) (hBoff : Boff≤r^(159/100:ℝ))
    (hB0 : 0≤B) (hB : B≤r^(1/200:ℝ))
    (hΔ : Δ≤r^(101/100:ℝ))
    (hV : V≤r^(301/100:ℝ)) :
    3*(V+K*A+K^2*Boff+2*Δ*(K^2*B)+B*(K^2*B)^2)≤
      18*r^(3175/1000:ℝ) := by
  have hrp : 0<r := by linarith
  have hr0 := hrp.le
  have hM (x : ℝ) (h : x≤3175/1000) : r^x≤r^(3175/1000:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hr h
  have rpow_sq (x : ℝ) : (r^x)^2=r^(x+x) := by
    rw [pow_two,←Real.rpow_add hrp]
  have h1 : V≤r^(3175/1000:ℝ) := hV.trans (hM _ (by norm_num))
  have h2 : K*A≤r^(3175/1000:ℝ) := by
    refine (mul_le_mul hK hA hA0 (Real.rpow_nonneg hr0 _)).trans ?_
    rw [←Real.rpow_add hrp]
    exact hM _ (by norm_num)
  have h3 : K^2*Boff≤r^(3175/1000:ℝ) := by
    refine (mul_le_mul (pow_le_pow_left₀ hK0 hK 2) hBoff hBoff0 (sq_nonneg _)).trans ?_
    rw [rpow_sq,←Real.rpow_add hrp]
    exact hM _ (by norm_num)
  have h4base : K^2*B≤r^(1585/1000:ℝ) := by
    refine (mul_le_mul (pow_le_pow_left₀ hK0 hK 2) hB hB0 (sq_nonneg _)).trans_eq ?_
    rw [rpow_sq,←Real.rpow_add hrp]
    norm_num
  have h4 : Δ*(K^2*B)≤r^(3175/1000:ℝ) := by
    refine (mul_le_mul hΔ h4base (by positivity) (Real.rpow_nonneg hr0 _)).trans ?_
    rw [←Real.rpow_add hrp]
    exact hM _ (by norm_num)
  have h5 : B*(K^2*B)^2≤r^(3175/1000:ℝ) := by
    refine (mul_le_mul hB (pow_le_pow_left₀ (by positivity) h4base 2)
      (sq_nonneg _) (Real.rpow_nonneg hr0 _)).trans_eq ?_
    rw [rpow_sq,←Real.rpow_add hrp]
    norm_num
  linarith only [h1,h2,h3,h4,h5]

end
end JSP960.CriticalQuery.FixedSample

