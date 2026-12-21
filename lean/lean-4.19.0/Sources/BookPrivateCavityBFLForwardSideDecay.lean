module

public import BookPrivateCavityBFLForwardSideNumericAsym
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter
open Real
open scoped Topology

/-- A fixed-order pin moment beats every prescribed polynomial order by
taking the moment order larger than the target exponent times the side width. -/
theorem eventually_side_pin_moment_small (M r : ℕ) 
    (C K : ℝ) (h : K<(r:ℝ)/(M:ℝ)) :
    ∀ᶠ x : ℝ in atTop, C*(x^(-1/(M:ℝ)))^r ≤ x^(-K) := by
  have a : 0<(r:ℝ)/(M:ℝ)-K := sub_pos.mpr h
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop a).eventually_ge_atTop C] with x hx hcx
  have hp : 0<x := by linarith
  have he : (x^(-1/(M:ℝ)))^r = x^(-(r:ℝ)/(M:ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]
    congr 1
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_right hcx (Real.rpow_nonneg hp.le _)).trans_eq ?_
  rw [← Real.rpow_add hp]
  congr 1
  ring

/-- The concentration estimate is superpolynomial as soon as the exponent
product grows as a positive power. -/
theorem eventually_side_exponential_small (b eta K : ℝ) (he : eta<b) (hK : 0≤K) :
    ∀ᶠ x : ℝ in atTop, 2*Real.exp (-(x^b*x^(-eta))/2)≤x^(-K) := by
  have hp : 0<b-eta := sub_pos.mpr he
  have hT := (isLittleO_log_rpow_atTop hp).bound
    (show 0 < 1/(4*(K+1)) by positivity)
  have hE := (tendsto_rpow_atTop hp).eventually_ge_atTop (4*Real.log 2)
  filter_upwards [eventually_ge_atTop (1:ℝ),hT,hE] with x hx hlog hexp
  have hx0 : 0<x := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg hx),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hlog
  nth_rw 1 [← Real.exp_log (show 0<(2:ℝ) by norm_num)]
  rw [← Real.rpow_add hx0, ← Real.exp_add, Real.rpow_def_of_pos hx0 (-K)]
  apply Real.exp_le_exp.mpr
  have hlog' : Real.log x*(4*(K+1))≤x^(b-eta) := by
    apply (le_div_iff₀ (show 0<4*(K+1) by positivity)).mp
    simpa [one_div,div_eq_mul_inv,mul_comm] using hlog
  have hklog : 0≤Real.log x := Real.log_nonneg hx
  rw [show b + -eta = b-eta by ring]
  have hk := mul_nonneg hklog hK
  nlinarith only [hlog',hexp,hklog,hk]

end JSP960.BookPrivateCavity

