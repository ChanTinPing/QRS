module

public import CriticalQueryTrueResidualForestActualChordSitePower0795
public import CriticalQueryTrueResidualForestActualNativeComponentPowers
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
noncomputable section

/-- The actual cubic component count can pay the simultaneous hom-shape
and chord per-vertex errors, with a strictly negative power leftover. -/
theorem forest_shape_squared_energy_0795 (r C w v e A : ℝ)
    (hr : 1≤r) (hC : 0≤C) (hw : 0≤w) (hwU : w≤r^(3/200:ℝ))
    (hv : 0≤v) (hvU : v≤r^(-93/100:ℝ))
    (he : 0≤e) (heU : e≤C*r^(-17/20:ℝ))
    (hA : 0≤A) (hAU : A≤70000000000*r^(323/200:ℝ)) :
    (40*w^2*v+e)^2*A≤70000000000*(40+C)^2*r^(-17/200:ℝ) := by
  have hr0 : 0<r := zero_lt_one.trans_le hr
  have hW := mul_le_mul (pow_le_pow_left₀ hw hwU 2) hvU hv (by positivity)
  have hV : w^2*v≤r^(-9/10:ℝ) := by
    refine hW.trans_eq ?_
    rw [←Real.rpow_mul_natCast hr0.le,←Real.rpow_add hr0]
    congr 1
    norm_num
  have hPow : r^(-9/10:ℝ)≤r^(-17/20:ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hMain := mul_le_mul_of_nonneg_left (hV.trans hPow) (show (0:ℝ)≤40 by norm_num)
  have hE : 40*w^2*v+e≤(40+C)*r^(-17/20:ℝ) := by nlinarith only [hMain,heU]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hE 2) hAU hA (by positivity)).trans_eq ?_
  rw [mul_pow,←Real.rpow_mul_natCast hr0.le]
  rw [show (40+C)^2*r^((-17/20:ℝ)*(2:ℕ))*(70000000000*r^(323/200:ℝ))=
    70000000000*(40+C)^2*(r^((-17/20:ℝ)*(2:ℕ))*r^(323/200:ℝ)) by ring,
    ←Real.rpow_add hr0]
  congr 2
  norm_num

#print axioms forest_shape_squared_energy_0795
end
end JSP960.CriticalQuery.Predictable
