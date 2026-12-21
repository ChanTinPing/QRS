module

public import Response.Zigzag.Tilt
@[expose] public section
open Finset Real
noncomputable section
namespace Response.Zigzag.Tilt
variable {b : ℕ} {x j y : ℝ}

theorem tilt_min (hb : 2 ≤ b) (hj : 0 < j) (hc : critical b x j y) (z : ℝ) :
    free b x j y ≤ free b x j z := by
  let a := x/j*(z-y)
  have he (i : ℕ) : p b y i * exp (i*(z-y)) = monomial z i / Z b y := by
    unfold p monomial
    rw [mul_sub,exp_sub]
    field_simp
  have h1 (i : ℕ) (_ : i ∈ Ico 1 b) :
      (i*(z-y) - a + 1) * p b y i ≤ (monomial z i / Z b y) / exp a := by
    apply (mul_le_mul_of_nonneg_right (add_one_le_exp (i*(z-y)-a)) (p_pos hb y i).le).trans_eq
    rw [exp_sub,← he]
    ring
  have h2 := sum_le_sum h1
  have hu : ∑ i ∈ Ico 1 b, (i*(z-y) - a + 1) * p b y i = 1 := by
    simp only [add_mul,sub_mul,one_mul,mul_right_comm (↑_ : ℝ) (z-y),sum_add_distrib,
      sum_sub_distrib,← sum_mul,← mul_sum,total hb]
    unfold critical at hc
    rw [hc]
    unfold a
    ring
  rw [hu,← sum_div,← sum_div] at h2
  have hx : exp a ≤ Z b z / Z b y := (one_le_div (exp_pos _)).mp h2
  have hv := log_le_log (exp_pos _) hx
  rw [log_exp,log_div (z_pos hb z).ne' (z_pos hb y).ne'] at hv
  unfold a at hv
  rw [div_mul_eq_mul_div,div_le_iff₀ hj] at hv
  unfold free
  linarith

theorem tangent {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (r-t)*log t ≤ g r - g t := by
  have hh := log_le_sub_one_of_pos (div_pos ht hr)
  rw [log_div ht.ne' hr.ne'] at hh
  have hx := (le_div_iff₀ hr).mp (show log t-log r+1 ≤ t/r by linarith)
  unfold g; linarith

theorem step_log (hb : 2 ≤ b) (hx : (b:ℝ) < x) (hj : 1 < j)
    (hc : critical b x j y) (z : ℝ) :
    log (j-1) + b*z - log (Z b z) - b*log x ≤
      logWeight b (x-b) (j-1) z - logWeight b x j y := by
  have h1 := tangent (sub_pos.mpr hx) (show 0 < x by linarith [(Nat.cast_nonneg (α := ℝ) b)])
  have h2 := tangent (show 0 < j by linarith) (sub_pos.mpr hj)
  have h3 := tilt_min hb (show 0 < j by linarith) hc z
  unfold logWeight free at *
  linarith
end Response.Zigzag.Tilt
