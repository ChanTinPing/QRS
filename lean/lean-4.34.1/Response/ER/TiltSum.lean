module

public import Response.ER.Compact
@[expose] public section
open Real
noncomputable section
namespace Response.ER.Channel

theorem kernel_sum {d c f : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    HasSum (fun n : ℕ => poissonMass d n * c^n * (n * f^(n-1)))
      (d*c*exp (d*(c*f-1))) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,mul_zero,sub_zero]
  have h := (mass_total (mul_nonneg (mul_nonneg hd hc) hf)).mul_left (d*c*exp (d*(c*f-1)))
  rw [mul_one] at h
  apply h.congr_fun
  intro n
  simp only [poissonMass,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.add_sub_cancel,pow_succ,mul_pow]
  have he : exp (d*(c*f-1))*exp (-(d*c*f)) = exp (-d) := by rw [← exp_add]; congr 1; ring
  rw [← he]
  field_simp

def factor (k : ℕ) (d c f : ℝ) :=
  d * exp (d*(f-1)) + d*c*exp (d*(c*f-1))/k

theorem charged_sum {d c f : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hf : 0 ≤ f) (k : ℕ) (v : ℝ) :
    HasSum (fun n : ℕ => poissonMass d n * (1+c^n/k) * (n * f^(n-1)*v))
      (factor k d c f * v) := by
  have h := kernel_sum hd (show (0:ℝ) ≤ 1 by norm_num) hf
  simp only [one_pow,mul_one,one_mul] at h
  apply ((h.add ((kernel_sum hd hc hf).div_const (k:ℝ))).mul_right v).congr_fun
  intro n
  ring
end Response.ER.Channel
