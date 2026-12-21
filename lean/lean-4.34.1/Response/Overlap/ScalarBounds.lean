module

public import Response.Overlap.Row
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
open Real
noncomputable section
namespace Response.Overlap
variable {m L : ℝ}
theorem log16 : 2.5 ≤ log 16 := by
  rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
  push_cast
  linarith [log_two_gt_d9]

theorem scalar_bounds (hm : 0 < m) (he : L = log m) (h : 128 ≤ L) :
    32*L ≤ 0.0001*m ∧ L/2 ≤ log (m/(4*L)) ∧ 2*(12*L) ≤ m+1 ∧
    (12*L)*0.001+1 ≤ log ((m+1)/(4*(12*L))) := by
  have hl : 0 < L := by linarith
  have he' : exp L = m := by rw [he,exp_log hm]
  have h4 : 4*L ≤ exp (L/4) := by
    apply le_trans _ (quadratic_le_exp_of_nonneg (by positivity))
    nlinarith
  have h2 : (4*L)*(4*L) ≤ exp (L/2) := by
    rw [show L/2 = L/4+L/4 by ring,exp_add]
    exact mul_self_le_mul_self (by positivity) h4
  have hu : 2048*L ≤ exp (L/2) := by nlinarith
  have hv : exp (L/2)*exp (L/2) = m := by rw [← exp_add,add_halves,he']
  have hx : 32*L ≤ 0.0001*m := by
    have hi := mul_self_le_mul_self (by positivity) hu
    rw [hv] at hi
    nlinarith
  have hb : exp (L/2)*(4*(12*L)) ≤ m := by
    rw [← hv]
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  refine ⟨hx,?_,by linarith,?_⟩
  · rw [Real.le_log_iff_exp_le (by positivity),le_div_iff₀ (by positivity)]
    linarith [show 0 < exp (L/2)*L by positivity]
  apply le_trans (show 12*L*0.001+1 ≤ L/2 by linarith)
  rw [Real.le_log_iff_exp_le (by positivity),le_div_iff₀ (by positivity)]
  linarith
end Response.Overlap
