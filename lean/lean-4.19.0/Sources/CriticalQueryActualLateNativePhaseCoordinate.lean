module

public import CriticalQueryActualLateNativeDensityTuning
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
noncomputable section

/-- Exact rounding effect on the critical slack. Here x is the
density-calibrated reciprocal q, so this formulation avoids any
nominal-vs-actual density error. -/
theorem native_round_critical_coordinate (x t : ℝ) (hx : 0<x)
    (hPos : 0≤x+t*x^(2/3:ℝ)) :
    let r := ⌊x+t*x^(2/3:ℝ)⌋₊
    |((r:ℝ)/x-1)*x^(1/3:ℝ)-t|≤x^(-2/3:ℝ) := by
  let A := x+t*x^(2/3:ℝ)
  let r := ⌊A⌋₊
  have hLo : (r:ℝ)≤A := Nat.floor_le hPos
  have hHi : A<(r:ℝ)+1 := Nat.lt_floor_add_one A
  have hFloor : |(r:ℝ)-A|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hR : x^(1/3:ℝ)/x=x^(-2/3:ℝ) := by
    rw [show (-2/3:ℝ)=(1/3:ℝ)-1 by norm_num,Real.rpow_sub hx,Real.rpow_one]
  have hPow : x^(2/3:ℝ)*x^(-2/3:ℝ)=1 := by
    rw [←Real.rpow_add hx,show (2/3:ℝ)+(-2/3)=0 by norm_num,Real.rpow_zero]
  have hDiff : ((r:ℝ)/x-1)*x^(1/3:ℝ)-t=((r:ℝ)-A)*x^(-2/3:ℝ) := by
    calc
      _ = ((r:ℝ)-x)*(x^(1/3:ℝ)/x)-t := by field_simp [hx.ne']
      _ = _ := by rw [hR]; unfold A; nlinarith only [congrArg (fun y=>t*y) hPow]
  change |((r:ℝ)/x-1)*x^(1/3:ℝ)-t|≤_
  rw [hDiff,abs_mul,abs_of_nonneg (Real.rpow_nonneg hx.le _)]
  exact (mul_le_mul_of_nonneg_right hFloor (Real.rpow_nonneg hx.le _)).trans_eq (one_mul _)

#print axioms native_round_critical_coordinate
end
end JSP960.CriticalQuery.FixedSample
