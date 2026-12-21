module

public import Response.Regular.LowCriterion
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

def rareCut (k : ℕ) := 1/(k:ℝ)^20

theorem cutoff_scale {k : ℕ} (hk : 5 ≤ (k:ℝ)) :
    4*rareCut k ≤ minimumMass k := by
  have p : 0 < (k:ℝ) := by linarith
  unfold rareCut minimumMass
  field_simp
  exact (show (4:ℝ)*16 ≤ 5^18 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hk 18)

theorem penalty_scale {k : ℕ} (hk : 5 ≤ (k:ℝ)) (l : 1 ≤ log k) :
    rarePenalty (minimumMass k) (rareCut k) ≤ 1536*log k/(k:ℝ)^2 := by
  have p : 0 < (k:ℝ) := by linarith
  have u : 0 < log k := by linarith
  have g : log (1+4/rareCut k) ≤ 21*log k := by
    have h : 1+4/rareCut k ≤ (k:ℝ)^21 := by
      have e : 1 ≤ (k:ℝ)^20 := one_le_pow₀ (by linarith)
      unfold rareCut
      rw [one_div,div_inv_eq_mul,pow_succ]
      nlinarith only [e,mul_le_mul_of_nonneg_right hk (show 0 ≤ (k:ℝ)^20 by positivity)]
    have a := log_le_log (by unfold rareCut; positivity) h
    rw [log_pow] at a
    norm_num at a
    exact a
  have b : 2+1+log (1+4/rareCut k) ≤ 24*log k := by linarith
  unfold rarePenalty
  have s : 0 < rareCut k := by unfold rareCut; positivity
  have m : 0 < minimumMass k := by unfold minimumMass; positivity
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b s.le)
    (show 0 ≤ 4/minimumMass k by positivity)) ?_
  unfold minimumMass rareCut
  have d : 1 ≤ (k:ℝ)^16 := one_le_pow₀ (by linarith)
  field_simp
  <;> nlinarith

end Response.Regular
