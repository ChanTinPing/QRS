module

public import RemovalTerminalLawEarlyTrackingBFLRoleInteriorRelative
public import RemovalTerminalLawEarlyTrackingBFLRoleResidualBudget
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

theorem bflBoxRadius_linear (η : ℝ) (m : ℕ) (S : ℝ)
    (hη : 0≤η) (hη' : η≤1) (hS : 0≤S) :
    bflBoxRadius η m S≤(2*(m:ℝ)*2^m)*η*S := by
  have H : (1+η)^m-(1-η)^m≤(2*(m:ℝ)*2^m)*η := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hL : 0≤1-η := sub_nonneg.mpr hη'
      have hP : 0≤(1+η)^m-(1-η)^m :=
        sub_nonneg.mpr (pow_le_pow_left₀ hL (by linarith only [hη]) _)
      have hC : (1-η)^m≤1 := pow_le_one₀ hL (by linarith only [hη])
      have hN : 1≤(2:ℝ)^m := one_le_pow₀ (by norm_num)
      have hD : (1+η)^(m+1)-(1-η)^(m+1) =
          (1+η)*((1+η)^m-(1-η)^m)+2*η*(1-η)^m := by
        rw [pow_succ,pow_succ]
        ring
      rw [hD,Nat.cast_succ,pow_succ]
      have A := mul_le_mul_of_nonneg_right (show 1+η≤2 by linarith only [hη']) hP
      have B := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ)≤2)
      have C := mul_le_mul_of_nonneg_left hC (by positivity : 0≤2*η)
      have D := mul_le_mul_of_nonneg_left hN hη
      have H' := add_le_add (A.trans B) C
      refine H'.trans ?_
      nlinarith only [D,hη]
  exact mul_le_mul_of_nonneg_right H hS

/-- Dimensionless physical finite errors are controlled by one inverse
edge mass and one inverse live codegree, in addition to role errors. -/
theorem bflRole_scale_and_overlap_budget
    (qV W S Q x K j c e f : ℝ)
    (hqV : 0≤qV) (hQ : 0<Q) (hx : 0<x)
    (hj : 0≤j) (hc : 0≤c) (he : 0≤e) (hf : 0≤f)
    (hV : qV≤2*S) (hT : W≤2*S) (hK' : K≤2*x*Q) :
    qV*(c*x^2+j*x*K/Q)+(W*e+qV*f)/Q≤
      2*S*x*((c+2*j)*x+(e+f)/(x*Q)) := by
  have hJ : j*x*K/Q≤2*j*x^2 := by
    apply (div_le_iff₀ hQ).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hK' (mul_nonneg hj hx.le)]
  have hA : qV*(c*x^2+j*x*K/Q)≤2*S*((c+2*j)*x^2) := by
    refine (mul_le_mul_of_nonneg_left (show c*x^2+j*x*K/Q≤(c+2*j)*x^2 by linarith only [hJ]) hqV).trans ?_
    exact mul_le_mul_of_nonneg_right hV (by positivity)
  have hB : (W*e+qV*f)/Q≤(2*S*(e+f))/Q := by
    refine div_le_div_of_nonneg_right ?_ hQ.le
    linarith only [mul_le_mul_of_nonneg_right hT he,mul_le_mul_of_nonneg_right hV hf]
  refine (add_le_add hA hB).trans_eq ?_
  field_simp [hQ.ne',hx.ne']


end JSP960.RemovalTerminalLaw
