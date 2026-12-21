module

public import Response.Overlap.Quad
@[expose] public section
open Real
noncomputable section
namespace Response.Overlap.Shift
variable {z T : ℝ}
theorem log_charge (hz : 1/2 ≤ z) (hT : 1 ≤ T) (hu : z ≤ exp T) :
    z*(log z)^2 ≤ 16*T^2 * divCost z 1 := by
  have hp : 0 < z := by linarith
  have hd : 0 ≤ divCost z 1 := by simpa using test hp.le zero_lt_one 0
  have he : 16 * divCost z 1 ≤ 16*T^2 * divCost z 1 :=
    mul_le_mul_of_nonneg_right (by nlinarith) hd
  rcases le_total z 1 with hl|hl
  · have ha := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv,← one_div] at ha
    have hb := (le_div_iff₀ hp).mp (show -log z + 1 ≤ 1/z by linarith)
    have hc := log_nonpos hp.le hl
    have hx : -log z ≤ 2*(1-z) := by nlinarith
    have h1 : (log z)^2 ≤ (2*(1-z))^2 := by nlinarith
    apply le_trans _ he
    nlinarith [mul_le_of_le_one_left (sq_nonneg (log z)) hl,deficit hp.le zero_lt_one hl]
  have hd' := surplus zero_lt_one hl
  rcases le_total z 2 with hm|hm
  · have hi := log_le_sub_one_of_pos hp
    have hs := log_nonneg hl
    apply le_trans _ he
    nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (log z)),
      mul_le_mul_of_nonneg_right hm hd]
  have hx : z ≤ 16*divCost z 1 := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith [mul_nonneg (show 0 ≤ z-2 by linarith) (show 0 ≤ 3*z-2 by linarith)]
  have hlog := log_le_log hp hu
  rw [log_exp] at hlog
  calc
    _ ≤ 16*divCost z 1 * T^2 :=
      mul_le_mul hx (pow_le_pow_left₀ (log_nonneg hl) hlog _) (sq_nonneg _) (by positivity)
    _ = _ := by ring
end Response.Overlap.Shift
