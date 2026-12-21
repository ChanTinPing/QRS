module

public import CriticalQueryTrueResidualForestActualLocalScalar
public import CriticalQueryTrueResidualForestActualWidthPower
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Filter JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

theorem forest_branch_tail_from_power
    (R N D ω : ℝ) (w j : ℕ) (hR : 8≤R)
    (hNR : N≤R^2) (hD : R/32≤D) (hω : 0≤ω)
    (hPow : ω^j≤R^(-3:ℝ)) (hWidth : (w:ℝ)^(j+1)≤R^(1/4:ℝ)) :
    Real.sqrt (4*N/D-1)*Real.sqrt ((ω^2)^j*((w:ℝ)^(j+1))^2)≤1/2 := by
  have hr0 : 0<R := by linarith only [hR]
  have hd0 : 0<D := (by positivity : 0<R/32).trans_le hD
  have hA : 4*N/D≤128*R := by
    have hh := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNR (by norm_num)) hd0.le).trans
      (div_le_div_of_nonneg_left (by positivity : 0≤4*R^2) (by positivity : 0<R/32) hD)
    exact hh.trans_eq (by field_simp; ring)
  have hS := Real.sqrt_le_sqrt (show 4*N/D-1≤128*R by linarith only [hA])
  have hS' : Real.sqrt (128*R)≤12*Real.sqrt R := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤128)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (Real.sqrt_nonneg _)
  have hE : Real.sqrt ((ω^2)^j*((w:ℝ)^(j+1))^2)=ω^j*(w:ℝ)^(j+1) := by
    have hr : (ω^2)^j=(ω^j)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 2 j]
    rw [hr,←mul_pow,Real.sqrt_sq]
    positivity
  rw [hE]
  have hP := mul_le_mul hPow hWidth (by positivity : 0≤(w:ℝ)^(j+1))
    (by positivity : 0≤R^(-3:ℝ))
  refine (mul_le_mul (hS.trans hS') hP (by positivity) (by positivity)).trans ?_
  rw [Real.sqrt_eq_rpow,show 12*R^(1/2:ℝ)*(R^(-3:ℝ)*R^(1/4:ℝ))=
    12*(R^(1/2:ℝ)*(R^(-3:ℝ)*R^(1/4:ℝ))) by ring,←Real.rpow_add hr0,←Real.rpow_add hr0]
  have hh : R^((1/2:ℝ)+(-3+1/4))≤R^(-9/4:ℝ) := by norm_num
  refine (mul_le_mul_of_nonneg_left hh (by norm_num)).trans ?_
  have h4 : (8:ℝ)^(-9/4:ℝ)≤1/24 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤8)
      (by norm_num : (-9/4:ℝ)≤-2)
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤8),Real.rpow_two] at h
    exact h.trans (by norm_num)
  have hc := (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<8) hR
    (by norm_num : (-9/4:ℝ)≤0)).trans h4
  linarith only [hc]

#print axioms forest_branch_tail_from_power
end
end JSP960.CriticalQuery.Predictable
