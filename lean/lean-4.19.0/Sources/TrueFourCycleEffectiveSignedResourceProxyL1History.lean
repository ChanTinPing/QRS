module

public import TrueFourCycleEffectiveSignedResourceProxyAuxIntegral
public import TrueFourCycleEffectiveSignedResourceProxyAuxSum
public import TrueFourCycleEffectiveSignedResourceProxyPhaseChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookPrivateCavity
open scoped BigOperators Interval
noncomputable section

theorem effective_proxy_integrate_history {u : ℝ} (hu : 0≤u)
    (g w A B : ℝ→ℝ) (hg : ContinuousOn g (Icc 0 u)) (h0 : g 0=0)
    (hw : Continuous w) (ha : Continuous A) (hb : Continuous B)
    (hd : ∀ v∈Ioo 0 u,HasDerivAt g (w v*((1+A v)*(1+B v)-1)) v) :
    g u=∫ v in (0:ℝ)..u,w v*((1+A v)*(1+B v)-1) := by
  have hc : Continuous (fun v=>w v*((1+A v)*(1+B v)-1)) :=
    hw.mul (((continuous_const.add ha).mul (continuous_const.add hb)).sub continuous_const)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hg hd (hc.intervalIntegrable 0 u)
  rw [h0,sub_zero] at H
  exact H.symm

/-- Whole-roster source conversion in (6): the edge-correlation term
already appears with both mixed absolute marks before summation. -/
theorem effective_proxy_global_mixed_scale {D u A Z : ℝ}
    (hD : 1≤D) (hA : 0≤A) (hu : u∈Icc 0 (degreeGateNormHorizon D))
    (hZ : Z≤A*Real.exp (2*u)/D) :
    Z≤(2*A/Real.sqrt D)*Real.exp u := by
  have hD' := zero_lt_one.trans_le hD
  have hSQ := Real.sqrt_pos.mpr hD'
  have hEx : Real.exp u≤2*Real.sqrt D := by
    have H := Real.exp_le_exp.mpr (show 2*u≤2*degreeGateNormHorizon D by linarith only [hu.2])
    rw [effective_proxy_phase_left_exp hD',
      show Real.exp (2*u)=(Real.exp u)^2 by rw [sq,←Real.exp_add]; congr 1; ring] at H
    apply le_of_not_gt
    intro hb
    have h := mul_self_lt_mul_self (by positivity : 0≤2*Real.sqrt D) hb
    nlinarith only [h,H,Real.sq_sqrt hD'.le,hD]
  refine hZ.trans ?_
  have hEF := mul_le_mul_of_nonneg_left hEx (show 0≤(A/D)*Real.exp u by positivity)
  have h1 : A*Real.exp (2*u)/D=(A/D)*Real.exp u*Real.exp u := by
    rw [show Real.exp (2*u)=Real.exp u*Real.exp u by rw [←Real.exp_add]; congr 1; ring]; ring
  have h2 : (A/D)*Real.exp u*(2*Real.sqrt D)=(2*A/Real.sqrt D)*Real.exp u := by
    field_simp [hD'.ne',hSQ.ne']
    calc
      _ = 2*A*Real.exp u*(Real.sqrt D)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hD'.le]
  rwa [←h1,h2] at hEF

#print axioms effective_proxy_integrate_history
#print axioms effective_proxy_global_mixed_scale
end
end JSP960.TrueFourCycle
