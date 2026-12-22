module

public import BookPrivateCavityPhysicalBookAsymptotic
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Asymptotics
open scoped Topology

theorem relative_book_error {z ε : ℝ} {j : ℕ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hLo : (1-ε)^j ≤ z) (hHi : z ≤ (1+ε)^j) :
    |z-1| ≤ Real.exp ((j:ℝ)*ε)-1 := by
  have hL := (binomial_decay_bounds j hε hε1).2
  have hR : (1+ε)^j ≤ Real.exp ((j:ℝ)*ε) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ε |>.trans_eq' (by ring)) _
  have hExp := Real.add_one_le_exp ((j:ℝ)*ε)
  have hH := hHi.trans hR
  exact (abs_le.mpr ⟨by linarith only [hL,hLo,hExp],by linarith only [hH]⟩)

theorem relative_book_error_log_scale {z K x a : ℝ} {j : ℕ}
    (hx : 1 ≤ x) (hcap : (j:ℝ) ≤ K*Real.log x)
    (hε1 : 3*x^(-a/4) ≤ 1)
    (hLo : (1-3*x^(-a/4))^j ≤ z) (hHi : z ≤ (1+3*x^(-a/4))^j) :
    |z-1| ≤ Real.exp (3*K*Real.log x*x^(-a/4))-1 := by
  have hxp : 0 < x := by linarith
  have hE : 0 ≤ 3*x^(-a/4) := by positivity
  refine (relative_book_error hE hε1 hLo hHi).trans ?_
  have hm := mul_le_mul_of_nonneg_right hcap hE
  have he : ((j:ℝ)*(3*x^(-a/4))) ≤ 3*K*Real.log x*x^(-a/4) := by
    exact hm.trans_eq (by ring)
  have hh := Real.exp_le_exp.mpr he
  linarith

theorem log_scale_book_error_tendsto_zero (K : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.exp (3*K*Real.log x*x^(-a/4))-1) atTop (𝓝 0) := by
  have hq := (isLittleO_log_rpow_atTop (show 0 < a/4 by linarith)).tendsto_div_nhds_zero
  have hqx : Tendsto (fun x : ℝ => 3*K*Real.log x*x^(-a/4)) atTop (𝓝 0) := by
    have h := hq.const_mul (3*K)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [neg_div,Real.rpow_neg hx.le]
    ring
  have hc := (Real.continuous_exp.continuousAt.tendsto.comp hqx).sub
    (tendsto_const_nhds (x := (1:ℝ)))
  simpa [Function.comp_def] using hc

end JSP960.BookPrivateCavity

