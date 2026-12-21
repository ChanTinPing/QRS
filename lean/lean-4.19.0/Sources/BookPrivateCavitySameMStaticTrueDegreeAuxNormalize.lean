module

public import BookPrivateCavitySameMStaticTrueDegreeAuxRelative
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

/-- Normalization costs the largest exponent error times the logarithmic
density length, not the inverse probability of the motif. -/
theorem aux_relative_of_exponent_window
    {p L r lo hi M e : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hL : -Real.log p ≤ L)
    (he : 0 ≤ e) (hLe : L*e ≤ 1/2)
    (hlo : lo-r ≤ e) (hhi : r-hi ≤ e)
    (hM : p^lo ≤ M ∧ M ≤ p^hi) :
    1-L*e ≤ M/p^r ∧ M/p^r ≤ 1+2*(L*e) := by
  have hp0 := Real.rpow_pos_of_pos hp r
  have hlog : Real.log p ≤ 0 := Real.log_nonpos hp.le hp1
  have h1 : -(L*e) ≤ Real.log p*(lo-r) := by
    have h := mul_le_mul_of_nonpos_left hlo hlog
    have hh := mul_le_mul_of_nonneg_right hL he
    linarith only [h,hh]
  have h2 : Real.log p*(hi-r) ≤ L*e := by
    have h := mul_le_mul_of_nonpos_left (show -e≤hi-r by linarith) hlog
    have hh := mul_le_mul_of_nonneg_right hL he
    linarith only [h,hh]
  have hPow (z : ℝ) : p^z/p^r=Real.exp (Real.log p*(z-r)) := by
    rw [←Real.rpow_sub hp,Real.rpow_def_of_pos hp]
  have hx : 0 ≤ L*e := mul_nonneg (by linarith) he
  have hex : Real.exp (L*e) ≤ 1+2*(L*e) := by
    have hpos : 0<1-L*e := by linarith
    have hg : 1-L*e ≤ Real.exp (-(L*e)) := by
      have h := Real.add_one_le_exp (-(L*e))
      linarith
    rw [Real.exp_neg] at hg
    have hEpos := Real.exp_pos (L*e)
    rw [← one_div] at hg
    have hmul := (le_div_iff₀ hEpos).mp hg
    apply (le_of_mul_le_mul_right ?_ hpos)
    nlinarith only [hmul,mul_nonneg hx (show 0≤1-2*(L*e) by linarith)]
  constructor
  · have h := Real.add_one_le_exp (-(L*e))
    have h' := Real.exp_le_exp.mpr h1
    have hm := div_le_div_of_nonneg_right hM.1 hp0.le
    rw [hPow] at hm
    linarith only [h,h',hm]
  · have hm := div_le_div_of_nonneg_right hM.2 hp0.le
    rw [hPow] at hm
    exact hm.trans ((Real.exp_le_exp.mpr h2).trans hex)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
