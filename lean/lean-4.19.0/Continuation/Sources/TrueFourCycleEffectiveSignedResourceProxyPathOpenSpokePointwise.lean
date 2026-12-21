module

public import TrueFourCycleEffectiveSignedResourceProxyPathSharedCentre
public import TrueFourCycleEffectiveSignedResourceProxyPositiveSpokeSeries
@[expose] public section

namespace JSP960.TrueFourCycle
open Set
noncomputable section

/-- Positive bound for one packed interior spoke sector after both
Jacobians: two rims and the shared-spoke covariance use exactly
three tails. The outer life factors P and Q are unchanged. -/
theorem effective_proxy_open_spoke_pointwise
    {D κ P Q X Y a b A B T T' l r : ℝ} {p q : ℕ}
    (hD : 0<D) (hκ : 0≤κ) (hP : 0≤P) (hQ : 0≤Q)
    (hA : 0≤A) (hB : 0≤B) (hT : 0≤T)
    (hA' : A≤κ*Real.exp (-a)) (hB' : B≤κ*Real.exp (-b))
    (hT' : T≤κ*Real.exp (-(max a b))) (hT'' : 0≤T' ∧ T'≤1)
    (hl : 0≤l) (hr : 0≤r)
    (hl' : l≤(κ^2)^p*(X^p/((p.factorial:ℝ)*D^p)))
    (hr' : r≤(κ^2)^q*(Y^q/((q.factorial:ℝ)*D^q))) :
    |(T*(1-T')*A*B)*(P*l)*(Q*r)| *
      (Real.exp (2*a)/D)*(Real.exp (2*b)/D) ≤
      (P*Q)*((κ^2)^(p+q)*κ^3/D^(p+1+(q+1)))*
        (Real.exp (min a b)*effectiveFactorialLengthWeight X Y (p,q)) := by
  let jacA := Real.exp (2*a)/D
  let jacB := Real.exp (2*b)/D
  have hJA : 0≤jacA := by positivity
  have hJB : 0≤jacB := by positivity
  have hC : 0≤T*(1-T')*A*B :=
    mul_nonneg (mul_nonneg (mul_nonneg hT (sub_nonneg.mpr hT''.2)) hA) hB
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hC (mul_nonneg hP hl)) (mul_nonneg hQ hr))]
  have hM := effective_proxy_spoke_center_upper hD hA hB hA' hB' hκ hT hT' hT''
  change |jacA*jacB*T*(1-T')*A*B|≤_ at hM
  rw [abs_of_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hJA hJB) hT)
      (sub_nonneg.mpr hT''.2)) hA) hB)] at hM
  have hN : 0≤jacA*jacB*T*(1-T')*A*B :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hJA hJB) hT)
      (sub_nonneg.mpr hT''.2)) hA) hB
  calc
    _ = (P*Q)*((jacA*jacB*T*(1-T')*A*B)*l*r) := by
      unfold jacA jacB
      ring
    _ ≤ (P*Q)*((((κ^3/D^2)*Real.exp (min a b))*
          ((κ^2)^p*(X^p/((p.factorial:ℝ)*D^p))))*
          ((κ^2)^q*(Y^q/((q.factorial:ℝ)*D^q)))) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hP hQ)
      exact mul_le_mul (mul_le_mul hM hl' hl (hN.trans hM)) hr' hr
        (mul_nonneg (hN.trans hM) (hl.trans hl'))
    _ = _ := by
      have hpf : (p.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero p
      have hqf : (q.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero q
      unfold effectiveFactorialLengthWeight
      simp only [pow_add,pow_one]
      field_simp [hD.ne',hpf,hqf]
      ring

#print axioms effective_proxy_open_spoke_pointwise
end
end JSP960.TrueFourCycle
