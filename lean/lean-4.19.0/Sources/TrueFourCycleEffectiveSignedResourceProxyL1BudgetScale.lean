module

public import TrueFourCycleEffectiveSignedResourceProxyL1PhysicalScale
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

/-- Convert the explicit finite signed/mixed constant to an arbitrary
small polynomial allowance at the true prefix; no power of D is lost. -/
theorem effective_proxy_l1_source_scale {D X n p B K A : ℝ}
    (hD : 1≤D) (hX : 1≤X) (hn : 0≤n) (hpX : p≤X)
    (hK : 0≤K) (hA : 0≤A)
    (hBX : B≤n*X) (hKX : K≤n*X) (hAX : A≤n*X) :
    (5/2)*X*(B+156*p*K+384*A/Real.sqrt D)≤1353*n*X^3 := by
  have hX₀ : 0≤X := zero_le_one.trans hX
  have hSQ : 1≤Real.sqrt D := by
    have H := Real.sqrt_le_sqrt hD
    simpa only [Real.sqrt_one] using H
  have hSK : p*K≤n*X^2 := (mul_le_mul hpX hKX hK hX₀).trans_eq (by ring)
  have hB : B≤n*X^2 := by
    refine hBX.trans ?_
    have H := mul_le_mul_of_nonneg_left hX (show 0≤n*X by positivity)
    nlinarith only [H]
  have hAA : A/Real.sqrt D≤n*X^2 := by
    have H : A/Real.sqrt D≤A := (div_le_iff₀ (zero_lt_one.trans_le hSQ)).mpr
      (by simpa only [one_mul,mul_one,mul_comm] using mul_le_mul_of_nonneg_right hSQ hA)
    refine H.trans (hAX.trans ?_)
    have H' := mul_le_mul_of_nonneg_left hX (show 0≤n*X by positivity)
    nlinarith only [H']
  have hBgt : B+156*p*K+384*A/Real.sqrt D≤541*n*X^2 := by
    have H := add_le_add (add_le_add hB (mul_le_mul_of_nonneg_left hSK (by norm_num : (0:ℝ)≤156)))
      (mul_le_mul_of_nonneg_left hAA (by norm_num : (0:ℝ)≤384))
    exact (by
      rw [show 384*A/Real.sqrt D=384*(A/Real.sqrt D) by ring, mul_assoc 156 p K]
      exact H.trans_eq (by ring : n*X^2+156*(n*X^2)+384*(n*X^2)=541*n*X^2))
  exact (mul_le_mul_of_nonneg_left hBgt (by positivity)).trans
    (by nlinarith only [mul_nonneg hn (pow_nonneg hX₀ 3)])

#print axioms effective_proxy_l1_source_scale
end
end JSP960.TrueFourCycle
