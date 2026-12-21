module

public import Response.Regular.OrdinaryWindow
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem polynomial_payment {a b : ℝ} (h : a < b) (m d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ((N:ℝ)+1)^m *
      (((d:ℝ)*N+1)^m * exp (N*a)) ≤ exp (N*b) := by
  have u := (log_ratio (show Tendsto (fun i : ℕ => i) atTop atTop
    from tendsto_id)).const_mul (4*(m:ℝ))
  rw [mul_zero] at u
  filter_upwards [u.eventually (gt_mem_nhds (sub_pos.mpr h)),eventually_ge_atTop (d+2)]
    with N rate l
  have w : (d:ℝ)+2 ≤ N := by exact_mod_cast l
  have k : 2 ≤ (N:ℝ) := by linarith only [w,Nat.cast_nonneg (α:=ℝ) d]
  have p : 0 < (N:ℝ) := by linarith
  have g : (N:ℝ)+1 ≤ (N:ℝ)^2 := by nlinarith
  have v : (d:ℝ)*N+1 ≤ (N:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right w p.le,k]
  change 4*(m:ℝ)*(log N/(N:ℝ)) < b-a at rate
  rw [← mul_div_assoc,div_lt_iff₀ p] at rate
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) g m)
    (pow_le_pow_left₀ (by positivity) v m) (by positivity) (by positivity)) (exp_pos _).le).trans ?_
  rw [← pow_add,← pow_mul,← exp_log (by positivity : 0 < (N:ℝ)^(2*(m+m))),
    ← exp_add,log_pow]
  apply exp_le_exp.mpr
  push_cast
  linarith only [rate]

end Response.Regular
