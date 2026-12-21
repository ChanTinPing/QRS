module

public import BookPrivateCavityBookRelativeError
public import BookPrivateCavityWheelMartingale
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.OffPathEnvelope
open Filter Asymptotics
open scoped Topology BigOperators

theorem seeded_book_weight_normalized (r : ℕ) {N p : ℝ} (hN : 0 < N) :
    ((p*benchmark (N*p^2) 1)^(2*r))/(((2*N)⁻¹)^r) =
      (1-(1+2*(N*p^2))⁻¹)^r := by
  let D := N*p^2
  have hD : 0 ≤ D := by unfold D; positivity
  have hV : 0 < 1+2*D := by positivity
  have hs := benchmark_sq (D:=D) hD (show (0:ℝ)≤1 by norm_num)
  change benchmark D 1^2 = weight D 1 at hs
  unfold weight at hs
  simp only [mul_one] at hs
  have he : (p*benchmark D 1)^2/((2*N)⁻¹) = 1-(1+2*D)⁻¹ := by
    rw [mul_pow,hs]
    field_simp [hN.ne',hV.ne']
    unfold D
    ring
  change ((p*benchmark D 1)^(2*r))/(((2*N)⁻¹)^r) = _
  rw [pow_mul,← div_pow,he]

theorem seeded_book_weight_relative_error (r : ℕ) {N p : ℝ} (hN : 0 < N) :
    |((p*benchmark (N*p^2) 1)^(2*r))/(((2*N)⁻¹)^r)-1| ≤
      (r:ℝ)/(1+2*(N*p^2)) := by
  rw [seeded_book_weight_normalized r hN]
  let D := N*p^2
  have hD : 0 ≤ D := by unfold D; positivity
  have hV : 0 < 1+2*D := by positivity
  have hInv : (1+2*D)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_one hV).mpr (by linarith)
  have h0 : 0 ≤ (1+2*D)⁻¹ := inv_nonneg.mpr hV.le
  have hh := (binomial_decay_bounds r h0 hInv).2
  have hp := pow_le_one₀ (show 0 ≤ 1-(1+2*D)⁻¹ by linarith) (show 1-(1+2*D)⁻¹≤1 by linarith) (n:=r)
  rw [abs_of_nonpos (sub_nonpos.mpr hp)]
  rw [div_eq_mul_inv]
  linarith only [hh]

theorem seeded_book_log_scale_error_bound (r : ℕ) {N p K a : ℝ} (hN : 1 ≤ N)
    (hD : N^a ≤ N*p^2) (hr : (r:ℝ) ≤ K*Real.log N) :
    |((p*benchmark (N*p^2) 1)^(2*r))/(((2*N)⁻¹)^r)-1| ≤
      (K*Real.log N)*N^(-a) := by
  have hN0 : 0 < N := by linarith
  have hpos : 0 < N^a := Real.rpow_pos_of_pos hN0 _
  have hDs : N^a ≤ 1+2*(N*p^2) := by nlinarith [mul_nonneg hN0.le (sq_nonneg p)]
  refine (seeded_book_weight_relative_error r hN0).trans ?_
  rw [div_eq_mul_inv,Real.rpow_neg hN0.le]
  have hi := inv_anti₀ hpos hDs
  exact mul_le_mul hr hi (inv_nonneg.mpr (hpos.trans_le hDs).le)
    ((Nat.cast_nonneg r).trans hr)

theorem seeded_book_log_scale_limit {a : ℝ} (ha : 0 < a) (K : ℝ) :
    Tendsto (fun N : ℝ => (K*Real.log N)*N^(-a)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.const_mul K
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Real.rpow_neg hx.le]
  ring

end JSP960.BookPrivateCavity

