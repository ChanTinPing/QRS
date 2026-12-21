module

public import Response.ER.Lower
@[expose] public section
open Real MeasureTheory
noncomputable section
namespace Response.ER

theorem middle_numeric {x d t : ℝ} (hx : 0 < x) (hlog : 64 ≤ log x)
    (lo : (2*x-1)*log x-2 ≤ d) (hi : d ≤ (2*x-1)*log x)
    (ht : 1/4 ≤ t) (hu : t ≤ 3/4) :
    0 < log x - d*t/(x-1) - log (1+x*exp (-d*t/x)) + d/2*(t^2/x) := by
  have hxl := log_le_sub_one_of_pos hx
  have hm : 0 < x-1 := by linarith
  have h2 : 2 * log x ≤ x - 1 := by
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
    rw [log_sqrt hx.le] at h
    nlinarith [sq_sqrt hx.le]
  have hd : 2*x*(log x-1) ≤ d := by linarith
  have hd' : d ≤ 2*x*log x := by linarith
  have hpos : 0 < d := by nlinarith
  have dt : d*t/(x-1) ≤ d*t/x + 1 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show t ≤ 1 by linarith) hpos.le,
      mul_le_mul_of_nonneg_left h2 hx.le]
  have hxlog : x*exp (-d*t/x) = exp (log x-d*t/x) := by
    rw [sub_eq_add_neg,exp_add,exp_log hx,neg_mul,neg_div]
  rw [hxlog]
  have log2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  by_cases h : 0 ≤ log x-d*t/x
  · have e : 1 ≤ exp (log x-d*t/x) := one_le_exp_iff.mpr h
    have b := log_le_log (by positivity : 0 < 1+exp (log x-d*t/x))
      (show 1+exp (log x-d*t/x) ≤ 2*exp (log x-d*t/x) by linarith)
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at b
    have hq : (log x-1)*t^2 ≤ d/2*(t^2/x) := by
      field_simp
      linarith only [hd]
    have t2 : 1/16 ≤ t^2 := by nlinarith
    nlinarith only [b,dt,log2,hq,hlog,mul_le_mul_of_nonneg_left t2 (by linarith : 0 ≤ log x-1)]
  · have e : exp (log x-d*t/x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have b := (log_le_log (by positivity : 0 < 1+exp (log x-d*t/x))
      (show 1+exp (log x-d*t/x) ≤ 2 by linarith)).trans log2
    have hq : log x*(1-t)^2 ≤ log x-d*t/x + d/2*(t^2/x) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hd' (by nlinarith : 0 ≤ 2*t-t^2)]
    have t2 : 1/16 ≤ (1-t)^2 := by nlinarith
    nlinarith only [b,dt,hq,hlog,mul_le_mul_of_nonneg_left t2 (by linarith : 0 ≤ log x)]

theorem middle_positive {k : ℕ} {d : ℝ} (hk : 2 ≤ k) (hlog : 64 ≤ log k) (hd : 0 ≤ d)
    (lo : (2*(k:ℝ)-1)*log k-2 ≤ d) (hi : d ≤ (2*(k:ℝ)-1)*log k)
    (P : Law) (ht : 1/4 ≤ 1-wild P) (hu : 1-wild P ≤ 3/4) :
    0 < phi k d P := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  exact (middle_numeric hp hlog lo hi ht hu).trans_le (phi_lower hk hd P)
end Response.ER
