module

public import TrueFourCycleEffectiveSignedResourceProxyPathOmitRebaseRate
@[expose] public section

namespace JSP960.TrueFourCycle
open Set JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

/-- The same tiny scalar window already used by the accepted proxy
bootstrap makes the literal omit/survive ratio loss absorbable in the
equal-time signed budget, including at physical time one. -/
theorem effective_proxy_omit_rebase_small_scalar {D X u : ℝ} (hD : 1≤D) (hX : 1≤X)
    (hu : u∈Icc 0 (degreeGateNormHorizon D))
    (hSX : degreeGateNormHorizon D≤X) (hTiny : X^5/D≤1/10^12) :
    4*u/D≤1/2 ∧ (8*u/D)*Real.exp u≤1 := by
  have hP : 0<D := zero_lt_one.trans_le hD
  have hD' : X^5≤D/10^12 := by
    have H := (div_le_iff₀ hP).mp hTiny
    linarith only [H]
  have hU : u≤X := hu.2.trans hSX
  have hX₁ : X≤X^5 := by simpa only [pow_one] using pow_le_pow_right₀ hX (show (1:ℕ)≤5 by norm_num)
  have hX₂ : X^2≤X^5 := pow_le_pow_right₀ hX (show (2:ℕ)≤5 by norm_num)
  have hEx : Real.exp u≤2*Real.sqrt D := by
    have H := Real.exp_le_exp.mpr (show 2*u≤2*degreeGateNormHorizon D by linarith [hu.2])
    rw [effective_proxy_phase_left_exp hP,show Real.exp (2*u)=(Real.exp u)^2 by
      rw [sq,←Real.exp_add];congr 1;ring] at H
    by_contra! hh
    have hh' := mul_self_lt_mul_self (by positivity : 0≤2*Real.sqrt D) hh
    nlinarith only [hh',H,Real.sq_sqrt hP.le,hD]
  constructor
  · apply (div_le_iff₀ hP).2
    linarith only [hU,hX₁,hD',hD]
  · have hs : 0<Real.sqrt D := Real.sqrt_pos.mpr hP
    have hSmall : 16*X≤Real.sqrt D := by
      apply le_of_not_gt
      intro H
      have H' := mul_self_lt_mul_self hs.le H
      nlinarith only [H',Real.sq_sqrt hP.le,hX₂,hD',hD]
    calc
      _ ≤ (8*u/D)*(2*Real.sqrt D) := mul_le_mul_of_nonneg_left hEx (div_nonneg (mul_nonneg (by norm_num) hu.1) hP.le)
      _ = 16*u/Real.sqrt D := by field_simp [hP.ne',hs.ne'];nlinarith [Real.sq_sqrt hP.le]
      _ ≤ 1 := (div_le_one hs).2 (by linarith only [hU,hSmall])

#print axioms effective_proxy_omit_rebase_small_scalar
end
end JSP960.TrueFourCycle
