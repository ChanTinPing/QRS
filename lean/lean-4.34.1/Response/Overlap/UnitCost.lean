module

public import Response.Overlap.Row
@[expose] public section
open Finset Real
noncomputable section
namespace Response.Overlap
variable {x k b r : ℝ}

theorem unit_lower (hk : 0 < k) (hx : 0 ≤ x) :
    k * max (1/k-x) 0 ^ 2 ≤ 2*divCost x (1/k) := by
  have hp : 0 < 1/k := by positivity
  rcases le_total x (1/k) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have ht := mul_le_mul_of_nonneg_left (deficit hx hp h) hk.le
    apply ht.trans_eq
    field_simp
  rw [max_eq_right (sub_nonpos.mpr h)]
  have hu : 0 ≤ divCost x (1/k) := by simpa using test hx hp 0
  nlinarith

theorem unit_cost (hk : 0 < k) (hx : 0 ≤ x) (hr : x ≤ r)
    (hb : 0 < b) (h1 : 2*b ≤ k) (h2 : b*r+1 ≤ log (k/(4*b))) :
    b*(x-1/k)^2 ≤ divCost x (1/k) := by
  have hp : 0 < 1/k := by positivity
  have hu : 0 ≤ divCost x (1/k) := by simpa using test hx hp 0
  rcases le_total x (1/k) with h|h
  · have he := unit_lower hk hx
    rw [max_eq_left (sub_nonneg.mpr h),sub_sq_comm] at he
    linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (x-1/k))]
  rcases le_total (4*b*x) 1 with hl|hl
  · have ht := mul_le_mul_of_nonneg_left (surplus hp h) hb.le
    linarith [mul_le_mul_of_nonneg_right hl hu]
  have he : k/(4*b) ≤ x/(1/k) := by
    rw [one_div,div_inv_eq_mul,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hl hk.le]
  have hh := h2.trans (log_le_log (by positivity) he)
  have hsq : (x-1/k)^2 ≤ x*r := by
    nlinarith [mul_le_mul_of_nonneg_left hr hx,mul_le_mul_of_nonneg_left h hp.le]
  apply (mul_le_mul_of_nonneg_left hsq hb.le).trans
  unfold divCost
  linarith [mul_le_mul_of_nonneg_left hh hx]
end Response.Overlap
