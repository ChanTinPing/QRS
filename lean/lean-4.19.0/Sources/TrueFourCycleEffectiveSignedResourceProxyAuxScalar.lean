module

public import TrueFourCycleEffectiveSignedResourceProxyEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped Classical BigOperators Interval
noncomputable section

set_option maxHeartbeats 2300000 in
/-- Quotient in the effective proxy gate: keep the neutral time integral
`K` in the denominator and pay it separately in the auxiliary source. -/
theorem effective_proxy_gate_aux_quotient {Q m x h I J K : ℝ}
    (hQ : 0<Q) (hm : Q/2 ≤ m) (hx : |x|≤2)
    (hJ : 0≤J) (hJ₁ : J≤1) (hDen : 1/2≤1-I-K) :
    |(x+h/m)*(1-J)/(1-I-K)-x|≤4*(|h|/Q+|K|+|I-J|) := by
  have hm₀ : 0 < m := by linarith
  have hDen₀ : 0<1-I-K := by linarith
  have hQm : |h|/m≤2*(|h|/Q) := by
    have H := div_le_div_of_nonneg_left (abs_nonneg h) (show 0<Q/2 by positivity) hm
    exact H.trans_eq (by ring)
  have hEq : (x+h/m)*(1-J)/(1-I-K)-x =
      ((h/m)*(1-J)+x*((I-J)+K))/(1-I-K) := by
    field_simp [hm₀.ne',hDen₀.ne']
    ring
  rw [hEq,abs_div,abs_of_pos hDen₀]
  apply (div_le_iff₀ hDen₀).mpr
  have hOne : 0≤1-J := sub_nonneg.mpr hJ₁
  have h₁ : |(h/m)*(1-J)|≤2*(|h|/Q) := by
    rw [abs_mul,abs_of_nonneg hOne,abs_div,abs_of_pos hm₀]
    exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hm₀.le) (by linarith)).trans hQm
  have h₂ : |x*((I-J)+K)|≤2*(|I-J|+|K|) := by
    rw [abs_mul]
    exact mul_le_mul hx (abs_add_le _ _) (abs_nonneg _) (by norm_num)
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_left hDen
    (by positivity : 0≤4*(|h|/Q+|K|+|I-J|))]

theorem effective_proxy_pair_aux_bill {D w y z : ℝ} (hD : 0<D)
    (hw : |w|≤4/D) (hz : |z|≤1) : |w*((1+y)*(1+z)-1)|≤8/D*(|y|+|z|) := by
  rw [show (1+y)*(1+z)-1=y+z+y*z by ring,abs_mul]
  have H : |y*z|≤|y| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hz
  have h : |y+z+y*z|≤2*(|y|+|z|) := by
    have h₁ := (abs_add_le _ _).trans (add_le_add (abs_add_le y z) H)
    linarith [abs_nonneg z]
  exact (mul_le_mul hw h (abs_nonneg _) (by positivity)).trans_eq (by ring)

#print axioms effective_proxy_gate_aux_quotient
#print axioms effective_proxy_pair_aux_bill
end
end JSP960.TrueFourCycle
