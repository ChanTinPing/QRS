module

public import Response.Regular.SoftDecay
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem uniform_soft_rates (C : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, |(d:ℝ)-2*k*log k| ≤ C*log k →
      SoftRates k (2*slotDiscount k d t*exp 1) ((d+1:ℕ):ℝ) (softH k) (softZ k) (softY k) := by
  filter_upwards [uniform_discount C ht (show (0:ℝ)<1/10^15 by norm_num),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (10^15*|C|+2))] with k r h
  intro d win
  have g : 1 ≤ (k:ℝ) := by linarith only [h,abs_nonneg C]
  have m := discount_pos (d:=d) g ht
  have l := log_nonneg g
  refine soft_decay (by linarith) l (by have := zero_le_one.trans m; positivity)
    (r d win) ?_
  push_cast
  linarith only [(abs_le.mp win).1,mul_le_mul_of_nonneg_right h l,
    mul_le_mul_of_nonneg_right (le_abs_self C) l,l]

end Response.Regular
