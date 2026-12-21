module

public import Response.Regular.PriceLimit
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem polylog_rate (C : ℝ) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ k : ℕ in atTop, C*log k^n ≤ exp (log k*a) := by
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have z := (isLittleO_log_rpow_atTop (show (0:ℝ) < a/n by positivity)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have r := (z.pow n).const_mul C
  rw [zero_pow hn.ne',mul_zero] at r
  filter_upwards [r.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    eventually_ge_atTop (1:ℕ)] with k m hk
  have p : 0 < (k:ℝ) := by exact_mod_cast hk
  simp only [Function.comp_apply,rpow_def_of_pos p,div_pow,← exp_natCast_mul] at m
  rw [show (n:ℝ)*(log k*(a/n)) = log k*a by field_simp,
    ← mul_div_assoc,div_lt_iff₀ (exp_pos _),one_mul] at m
  exact m.le

theorem uniform_slot_window (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, |(d:ℝ)-2*k*log k| ≤ C*log k →
      1 ≤ log k ∧ 1999/1000*k*log k ≤ ((d+1:ℕ):ℝ) ∧
        ((d+1:ℕ):ℝ) ≤ 3*k*log k := by
  filter_upwards [(log_grows (show Tendsto (fun i : ℕ => i) atTop atTop from tendsto_id)).eventually
    (eventually_ge_atTop 1), (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (1000*|C|+2))] with k l h
  intro d m
  obtain ⟨u,v⟩ := abs_le.mp m
  have n : 0 ≤ log k := by linarith
  have z := mul_le_mul_of_nonneg_right h n
  have y := mul_le_mul_of_nonneg_right (le_abs_self C) n
  push_cast
  exact ⟨l,by linarith,by linarith⟩

end Response.Regular
