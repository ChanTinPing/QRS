module

public import CriticalQueryTrueResidualForestSwitch
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
noncomputable section

/-- If one exterior is impossible, clipping pays one. At two impossible
exteriors the prefactor is zero, so that convention is harmless. -/
def forestClippedLogError (a b : ℝ) : ℝ :=
  if 0<a∧0<b then min 1 ((Real.log a-Real.log b)^2) else 1

theorem forestClippedLogError_symm (a b : ℝ) :
    forestClippedLogError a b=forestClippedLogError b a := by
  unfold forestClippedLogError
  have h : (Real.log a-Real.log b)^2=(Real.log b-Real.log a)^2 := by ring
  by_cases ha : 0<a <;> by_cases hb : 0<b <;> simp [ha,hb,h]

theorem forest_sqrt_difference_clip (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    (√a-√b)^2≤(a+b)*forestClippedLogError a b := by
  have hTriv : (√a-√b)^2≤a+b := by
    rw [sub_sq,Real.sq_sqrt ha,Real.sq_sqrt hb]
    nlinarith only [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  wlog hba : b≤a generalizing a b with hSw
  · rw [forestClippedLogError_symm,add_comm a b,show √a-√b= -(√b-√a) by ring,neg_sq]
    exact hSw b a hb ha (by simpa only [show √b-√a= -(√a-√b) by ring,neg_sq,add_comm b a] using hTriv)
      (le_of_not_ge hba)
  by_cases h : 0<a∧0<b
  · rw [forestClippedLogError,ite_eq_left h,mul_min_of_nonneg _ _ (add_nonneg ha hb),mul_one]
    apply le_min hTriv
    let d := Real.log a-Real.log b
    have hd : 0≤d := sub_nonneg.mpr (Real.log_le_log h.2 hba)
    have hExp : (Real.exp (-d/2))*(Real.exp (-d/2))=b/a := by
      rw [←Real.exp_add,show -d/2+-d/2=Real.log b-Real.log a by unfold d; ring,
        Real.exp_sub,Real.exp_log h.1,Real.exp_log h.2]
    have hEq : √b=√a*Real.exp (-d/2) := by
      apply (Real.sqrt_eq_iff_mul_self_eq hb (by positivity)).mpr
      calc
        b = a*(b/a) := by field_simp [h.1.ne']
        _ = _ := by rw [←hExp]; nlinarith only [Real.mul_self_sqrt ha]
    have h₁ : 0≤1-Real.exp (-d/2) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (by norm_num)))
    have h₂ : 1-Real.exp (-d/2)≤d/2 := by linarith only [Real.add_one_le_exp (-d/2)]
    rw [hEq]
    change (√a-√a*Real.exp (-d/2))^2≤(a+b)*d^2
    rw [show √a-√a*Real.exp (-d/2)=√a*(1-Real.exp (-d/2)) by ring,mul_pow,Real.sq_sqrt ha]
    have hSq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ 2) ha
    calc
      _ ≤ a*(d/2)^2 := hSq
      _ ≤ a*d^2 := mul_le_mul_of_nonneg_left (by
        rw [show (d/2)^2=d^2/4 by ring]
        exact div_le_self (sq_nonneg d) (by norm_num)) ha
      _ ≤ (a+b)*d^2 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (sq_nonneg d)
  · simpa only [forestClippedLogError,ite_eq_right h,mul_one] using hTriv

end
end JSP960.CriticalQuery.Predictable
