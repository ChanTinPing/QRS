module

public import Response.Overlap.TailCost
@[expose] public section
open Real
noncomputable section
namespace Response.Overlap
variable {m u L : ℝ}
theorem low_gain (hm : 0 < m) (hu : 0 ≤ u) (hc : m*u ≤ 16)
    (hL : 0 ≤ L) (hs : 32*L ≤ 0.0001*m) :
    u*(1-log (m*u)+2*u*L+0.0001) ≤ 1.01/m := by
  have h1 : 2*u*L ≤ 0.0001 := by
    apply le_of_mul_le_mul_right _ hm
    linarith [mul_le_mul_of_nonneg_right hc hL]
  have h2 := test (mul_nonneg hm.le hu) zero_lt_one 0
  simp only [zero_mul,mul_zero,exp_zero,sub_self,divCost,div_one] at h2
  rw [le_div_iff₀ hm]
  linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hm.le hu)]

theorem high_gain (hm : 0 < m) (hu : u ≤ 0.1) (hc : 16 ≤ m*u)
    (hL : 128 ≤ L) (hs : L/2 ≤ log (m/(4*L))) (h16 : 2.5 ≤ log 16) :
    u*(1-log (m*u)+2*u*L+0.0001) ≤ -(0.95*u) := by
  have hp : 0 < u := pos_of_mul_pos_right (by linarith : 0 < m*u) hm.le
  have he : 1-log (m*u)+2*u*L+0.0001 ≤ -0.95 := by
    rcases le_total (4*u*L) 1 with h|h
    · linarith [log_le_log (show (0:ℝ)<16 by norm_num) hc]
    have hl : 0 < L := by linarith
    have hi : m/(4*L) ≤ m*u := by
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left h hm.le]
    have hv := hs.trans (log_le_log (by positivity) hi)
    linarith [mul_le_mul_of_nonneg_right hu hl.le]
  linarith [mul_le_mul_of_nonneg_left he hp.le]
end Response.Overlap
