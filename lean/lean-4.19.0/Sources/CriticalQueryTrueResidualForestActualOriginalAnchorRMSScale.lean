module

public import CriticalQueryTrueResidualForestActualOriginalAnchorExponent
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Filter
open scoped Topology
noncomputable section

theorem forest_original_anchor_RMS_scale
    (R d H c e v D q U : ℝ) (hR : 1≤R)
    (hd : R/32≤d) (hH : R^2/8≤H)
    (hc : 0≤c) (hc1 : c≤1) (he : 0≤e) (heU : e≤2*R^(53/100:ℝ))
    (hD : 0≤D) (hDU : D≤2*R) (hq : 0≤q) (hqU : q≤4/R)
    (hU : 0≤U) (hUU : U≤R^(301/100:ℝ))
    (hv : v≤(2*c^2*U+4*H*e^2+4*q^2*D^2*U)/(H*d^2)) :
    v≤2113536*R^(-99/100:ℝ)+16384*R^(-47/50:ℝ) := by
  have r0 : 0<R := zero_lt_one.trans_le hR
  have hd0 : 0<d := (by positivity : 0<R/32).trans_le hd
  have hH0 : 0<H := (by positivity : 0<R^2/8).trans_le hH
  have hQ : q*D≤8 := (mul_le_mul hqU hDU hD (by positivity)).trans_eq (by field_simp; ring)
  have hQ2 : (q*D)^2≤64 := (pow_le_pow_left₀ (mul_nonneg hq hD) hQ 2).trans_eq (by norm_num)
  have hC2 : c^2≤1 := (pow_le_pow_left₀ hc hc1 2).trans_eq (by norm_num)
  have hNum : 2*c^2*U+4*q^2*D^2*U≤258*U := by
    have h1 := mul_le_mul_of_nonneg_right hC2 (show 0≤2*U by positivity)
    have h2 := mul_le_mul_of_nonneg_right hQ2 (show 0≤4*U by positivity)
    nlinarith only [h1,h2]
  have hD2 := pow_le_pow_left₀ (by positivity : 0≤R/32) hd 2
  have hDen : R^4/8192≤H*d^2 := by
    exact (le_of_eq (show R^4/8192=(R^2/8)*(R/32)^2 by ring)).trans
      (mul_le_mul hH hD2 (sq_nonneg _) hH0.le)
  have hDD : 0<H*d^2 := by positivity
  have hP : (2*c^2*U+4*q^2*D^2*U)/(H*d^2)≤2113536*R^(-99/100:ℝ) := by
    refine ((div_le_div_of_nonneg_right hNum hDD.le).trans
      (div_le_div_of_nonneg_left (show 0≤258*U by positivity) (by positivity) hDen)).trans ?_
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hUU (by norm_num : (0:ℝ)≤258))
      (show 0≤R^4/8192 by positivity)
    refine hh.trans_eq ?_
    calc
      _ = 2113536*(R^(301/100:ℝ)/R^4) := by field_simp; ring
      _ = _ := by rw [show R^4=R^(4:ℝ) by norm_cast,←Real.rpow_sub r0]; congr 2; norm_num
  have hE : 4*e^2/d^2≤16384*R^(-47/50:ℝ) := by
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he heU 2) (by norm_num : (0:ℝ)≤4)
    refine ((div_le_div_of_nonneg_right hs (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hD2)).trans_eq ?_
    rw [mul_pow,←Real.rpow_mul_natCast r0.le]
    calc
      _ = 16384*(R^(53/100*(2:ℕ):ℝ)/R^2) := by field_simp; ring
      _ = _ := by rw [←Real.rpow_two,←Real.rpow_sub r0]; congr 2; norm_num
  refine hv.trans ?_
  rw [show (2*c^2*U+4*H*e^2+4*q^2*D^2*U)/(H*d^2)=
    (2*c^2*U+4*q^2*D^2*U)/(H*d^2)+4*e^2/d^2 by field_simp; ring]
  exact add_le_add hP hE

#print axioms forest_original_anchor_RMS_scale
end
end JSP960.CriticalQuery.FixedSample
