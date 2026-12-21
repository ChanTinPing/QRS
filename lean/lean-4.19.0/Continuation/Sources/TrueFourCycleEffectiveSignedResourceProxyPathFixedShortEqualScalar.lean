module

public import TrueFourCycleEffectiveSignedResourceProxyPathFixedShortCentre
public import TrueFourCycleEffectiveSignedResourceProxyPathIndependentUniformWord
public import TrueFourCycleEffectiveSignedResourceProxyPathTopologyBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Interval
noncomputable section

theorem effective_proxy_fixed_short_boundary_phase (p : ℕ) {U : ℝ} (hU : 0≤U) :
    effectiveProxyRepeatBoundaryPhaseCost p U ≤ U*(Real.exp U*(U^p/(p.factorial:ℝ))) := by
  let F := fun x=>Real.exp x*((U-x)^p/(p.factorial:ℝ))
  let C := Real.exp U*(U^p/(p.factorial:ℝ))
  have hf : Continuous F := by unfold F; fun_prop
  unfold effectiveProxyRepeatBoundaryPhaseCost
  change (∫ x in (0:ℝ)..U,F x)≤_
  calc
    _ ≤ ∫ x in (0:ℝ)..U,C :=
      integral_mono_on hU (hf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (by
        intro x hx
        unfold F C
        have hX := sub_nonneg.mpr hx.2
        have hP := pow_le_pow_left₀ hX (sub_le_self U hx.1) p
        have he := Real.exp_le_exp.mpr hx.2
        gcongr)
    _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

/-- At equality of the two phase horizons the central factor repairs
exactly one of the two endpoint exponentials; the other one stays
as a saving on the fixed-short wheel. -/
theorem effective_proxy_fixed_short_equal_phase_scale (u C : ℝ) :
    (2*Real.exp (-(u+u)))*(Real.exp u*C) = 2*Real.exp (-u)*C := by
  have h : Real.exp (-(u+u))*Real.exp u=Real.exp (-u) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [show (2*Real.exp (-(u+u)))*(Real.exp u*C) =
    2*(Real.exp (-(u+u))*Real.exp u)*C by ring,h]

/-- Even the duplicate’s additional D⁻¹ dominates one endpoint
survival throughout the actual admissible physical window. -/
theorem effective_proxy_independent_word_inverse_absorbs_endpoint
    {D u : ℝ} (hD : 1≤D) (hu : u∈Icc 0 (degreeGateNormHorizon D)) :
    D⁻¹≤2*Real.exp (-u) := by
  have hD₀ : 0<D := by linarith
  have hS : Real.sqrt D≤D := by
    have hd : Real.sqrt D≥1 := by rw [←Real.sqrt_one]; exact Real.sqrt_le_sqrt hD
    have H := mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg D)
    rw [one_mul,←sq,Real.sq_sqrt hD₀.le] at H
    exact H
  have hU : Real.exp u≤2*Real.sqrt D := by
    have H := Real.exp_le_exp.mpr (show 2*u≤2*degreeGateNormHorizon D by linarith [hu.2])
    rw [effective_proxy_phase_left_exp hD₀,show Real.exp (2*u)=(Real.exp u)^2 by
      rw [sq,←Real.exp_add]; congr 1; ring] at H
    by_contra! hh
    have hh' := mul_self_lt_mul_self (by positivity : 0≤2*Real.sqrt D) hh
    nlinarith only [hh',H,Real.sq_sqrt hD₀.le,hD]
  rw [Real.exp_neg]
  have h := hU.trans (mul_le_mul_of_nonneg_left hS (by norm_num : (0:ℝ) ≤ 2))
  rw [←one_div, ←div_eq_mul_inv, div_le_div_iff₀ hD₀ (Real.exp_pos u), one_mul]
  exact h

#print axioms effective_proxy_independent_word_inverse_absorbs_endpoint
end
end JSP960.TrueFourCycle
