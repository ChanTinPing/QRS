module

public import Response.Overlap.LogCharge
public import Response.Overlap.Mgf
@[expose] public section
open Real
noncomputable section
namespace Response.Overlap.Shift
variable {T d z : ℝ}
def rate (T d : ℝ) := 8*exp (-T) + 64*T^2/d

theorem fee_cost (hT : 1 ≤ T) (hd : 8*T^2 ≤ d) (hz : 0 ≤ z) (hu : z ≤ exp T) :
    fee T d z ≤ rate T d * divCost z 1 := by
  have hp : 0 < d := by nlinarith
  have hl : exp (-T) ≤ 1/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp T]
  have hc : 0 ≤ divCost z 1 := by simpa using test hz zero_lt_one 0
  rcases le_total z (1/2) with hs|hs
  · have hh := deficit hz zero_lt_one (by linarith : z ≤ 1)
    have ha : 1/8 ≤ divCost z 1 := by nlinarith
    have hb := fee_bound hT hd hz hu
    apply hb.trans
    have hv : 0 ≤ 4*T^2/d := by positivity
    rw [show rate T d = 8*exp (-T) + 16*(4*T^2/d) by unfold rate; ring]
    linarith [mul_le_mul_of_nonneg_left ha (exp_pos (-T)).le,
      mul_le_mul_of_nonneg_left (show z+exp (-T) ≤ 16*divCost z 1 by linarith) hv]
  have hi : 0 < z := by linarith
  have ha : clip T z = z := max_eq_left (hl.trans hs)
  have hh := (estimates hT hz hu).1
  rw [ha] at hh
  have he := (error_le hh hT hd).2
  have hb := log_charge hs hT hu
  have hx : divCost z z = 0 := by simp [divCost,hi.ne']
  rw [fee,ha,hx,zero_add,rate]
  apply (mul_le_mul_of_nonneg_left he hz).trans
  rw [add_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  field_simp
  linarith
end Response.Overlap.Shift
