module

public import TrueFourCycleRestoreSignedProbeFold
public import TrueFourCycleRestoreSupportAggregate
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline
open scoped BigOperators Topology Classical
noncomputable section

/-- Finite scalar estimate for the local relative replacement. No small
    absolute approximation is multiplied by a large raw roster count:
    a present terminal factor, a missing-center factor and the chord
    all remain in the bill until they restore the five powers. -/
theorem restore_calibration_five_powers
    (p ppad Q b : ℝ) (r s : ℕ) (hr : r≤4) (hs : s≤6) (h5 : 5≤s+4-r)
    (hp : p∈Icc (0:ℝ) 1) (hpad : 0≤ppad ∧ ppad≤2*p)
    (hQ : 0≤Q) (hb : 0≤b ∧ b≤2*p*Q) :
    ppad^s*b^(4-r)*Q^r ≤ 1024*p^5*Q^4 := by
  let m := 4-r
  have hm : m+r=4 := by dsimp [m]; omega
  have hSp : 5≤s+m := by dsimp [m]; omega
  have hMul : ppad^s*b^m ≤ (2*p)^s*(2*p*Q)^m :=
    mul_le_mul (pow_le_pow_left₀ hpad.1 hpad.2 _)
      (pow_le_pow_left₀ hb.1 hb.2 _) (pow_nonneg hb.1 _) (pow_nonneg (mul_nonneg (by norm_num) hp.1) _)
  calc
    _ ≤ (2*p)^s*(2*p*Q)^m*Q^r := mul_le_mul_of_nonneg_right hMul (pow_nonneg hQ _)
    _ = ((2*p)^s*(2*p)^m)*(Q^m*Q^r) := by rw [mul_pow (2*p) Q m]; ring
    _ = (2:ℝ)^(s+m)*p^(s+m)*Q^4 := by rw [←pow_add,←pow_add,hm,mul_pow]
    _ ≤ 1024*p^5*Q^4 := by
      have h2 : (2:ℝ)^(s+m)≤1024 :=
        (pow_le_pow_right₀ (by norm_num) (show s+m≤10 by dsimp [m]; omega)).trans_eq (by norm_num)
      have hp5 := pow_le_pow_of_le_one hp.1 hp.2 hSp
      exact mul_le_mul_of_nonneg_right (mul_le_mul h2 hp5 (pow_nonneg hp.1 _) (by norm_num))
        (pow_nonneg hQ _)

theorem restore_benchmark_quartic_dimensional_scale
    (n p D : ℝ) (hn : 0<n) (hp : 0<p) (hD : D=n*p^2) :
    n^4*p^5*(benchmark D 1)^4*(Real.sqrt D)⁻¹≤n^(3/2:ℝ) := by
  have hD0 : 0<D := by rw [hD]; positivity
  have hS := Real.sqrt_pos.mpr hD0
  have hQ2 : (benchmark D 1)^2=(1+2*D)⁻¹ := by
    unfold benchmark
    rw [mul_one,inv_pow,Real.sq_sqrt (by positivity)]
  have hQ : (benchmark D 1)^2≤D⁻¹ := by
    rw [hQ2]
    exact inv_anti₀ hD0 (by linarith only [hD0])
  have hQQ : (benchmark D 1)^4≤(D⁻¹)^2 := by
    rw [show (4:ℕ)=2*2 from rfl,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hQ _
  have hRoot : Real.sqrt D=Real.sqrt n*p := by
    rw [hD,Real.sqrt_mul hn.le,Real.sqrt_sq_eq_abs,abs_of_pos hp]
  calc
    _ ≤ n^4*p^5*(D⁻¹)^2*(Real.sqrt D)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQQ (by positivity)) (by positivity)
    _ = n^(3/2:ℝ) := by
      rw [hRoot,hD,Real.sqrt_eq_rpow]
      have hNr := (Real.rpow_pos_of_pos hn (1/2:ℝ)).ne'
      field_simp [hp.ne',hn.ne',hNr]
      have hPow : n^(3/2:ℝ)*n^(1/2:ℝ)=n^2 := by
        rw [←Real.rpow_add hn,←Real.rpow_natCast n 2]
        norm_num
      calc
        _ = (n^(3/2:ℝ)*n^(1/2:ℝ))*(n^2*p^5) := by rw [hPow]; ring
        _ = _ := by ring

end
end JSP960.TrueFourCycle
