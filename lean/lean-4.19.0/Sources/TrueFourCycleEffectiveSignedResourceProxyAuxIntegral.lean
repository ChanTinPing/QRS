module

public import TrueFourCycleEffectiveSignedResourceProxyAuxScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section

theorem effective_proxy_pair_aux_integral_bill {D u : ℝ} (hD : 0<D) (hu : 0≤u)
    (w y z : ℝ→ℝ) (hwc : Continuous w) (hyc : Continuous y) (hzc : Continuous z)
    (hW : ∀ v∈Icc 0 u,|w v|≤4/D) (hZ : ∀ v∈Icc 0 u,|z v|≤1) :
    |∫ v in (0:ℝ)..u,w v*((1+y v)*(1+z v)-1)|≤
       (8/D)*(∫ v in (0:ℝ)..u,(|y v|+|z v|)) := by
  let f := fun v=>w v*((1+y v)*(1+z v)-1)
  have hf : Continuous f := hwc.mul (((continuous_const.add hyc).mul (continuous_const.add hzc)).sub continuous_const)
  have hM : Continuous (fun v=>(8/D)*(|y v|+|z v|)) :=
    continuous_const.mul (hyc.abs.add hzc.abs)
  calc
    _ ≤ ∫ v in (0:ℝ)..u,|f v| := by
      simpa only [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_integral_norm
        (μ:=volume) (f:=f) hu)
    _ ≤ ∫ v in (0:ℝ)..u,(8/D)*(|y v|+|z v|) :=
      intervalIntegral.integral_mono_on hu (hf.abs.intervalIntegrable 0 u)
        (hM.intervalIntegrable 0 u) (fun v hv=>effective_proxy_pair_aux_bill hD (hW v hv) (hZ v hv))
    _ = _ := by rw [intervalIntegral.integral_const_mul]

theorem effective_proxy_aux_local_from_history {Q m x h I J K D u : ℝ}
    (hQ : 0<Q) (hm : Q/2 ≤ m) (hx : |x|≤2) (hJ : 0≤J) (hJ₁ : J≤1)
    (hDen : 1/2≤1-I-K) (hD : 0<D) (hu : 0≤u)
    (w y z : ℝ→ℝ) (hwc : Continuous w) (hyc : Continuous y) (hzc : Continuous z)
    (hW : ∀ v∈Icc 0 u,|w v|≤4/D) (hZ : ∀ v∈Icc 0 u,|z v|≤1)
    (hI : I-J= ∫ v in (0:ℝ)..u,w v*((1+y v)*(1+z v)-1)) :
    |(x+h/m)*(1-J)/(1-I-K)-x|≤
      4*(|h|/Q+(8/D)*(∫ v in (0:ℝ)..u,(|y v|+|z v|)))+4*|K| := by
  have H := effective_proxy_pair_aux_integral_bill hD hu w y z hwc hyc hzc hW hZ
  rw [←hI] at H
  have hBound := effective_proxy_gate_aux_quotient (h:=h) hQ hm hx hJ hJ₁ hDen
  linarith only [hBound,H]

#print axioms effective_proxy_aux_local_from_history
end
end JSP960.TrueFourCycle
