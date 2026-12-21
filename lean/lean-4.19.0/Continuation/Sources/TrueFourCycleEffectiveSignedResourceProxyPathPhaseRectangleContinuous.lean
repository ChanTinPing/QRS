module

public import TrueFourCycleEffectiveSignedResourceProxyPathPhaseRectangle
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
open scoped Interval
noncomputable section

theorem effective_proxy_interval_parametric_continuous
    (G : ℝ→ℝ→ℝ) (hG : Continuous (Function.uncurry G)) {V : ℝ} (hV : 0≤V) :
    Continuous (fun x=>∫ y in (0:ℝ)..V,G x y) := by
  have h := continuous_parametric_integral_of_continuous (μ:=volume) hG
    (isCompact_Icc (a:=(0:ℝ)) (b:=V))
  convert h using 1
  funext x
  rw [intervalIntegral.integral_of_le hV,integral_Icc_eq_integral_Ioc]

/-- Joint continuity of a positive phase comparator is sufficient;
the original conditional tape integral need not be continuous. -/
theorem effective_proxy_phase_rectangle_continuous_majorant
    {D U V : ℝ} (hD : 0<D) (hU : 0≤U) (hV : 0≤V)
    (ht : effectiveLinkPhysicalTime D U≤1) (hs : effectiveLinkPhysicalTime D V≤1)
    (F G : ℝ→ℝ→ℝ)
    (hI : ∀ a∈Icc 0 (effectiveLinkPhysicalTime D U),
      IntervalIntegrable (F a) volume 0 (effectiveLinkPhysicalTime D V))
    (hO : IntervalIntegrable
      (fun a=>∫ b in (0:ℝ)..effectiveLinkPhysicalTime D V,F a b)
      volume 0 (effectiveLinkPhysicalTime D U))
    (hG : Continuous (Function.uncurry G))
    (hM : ∀ x∈Icc 0 U,∀ y∈Icc 0 V,
      |F (effectiveLinkPhysicalTime D x) (effectiveLinkPhysicalTime D y)| *
        (Real.exp (2*x)/D)*(Real.exp (2*y)/D)≤G x y) :
    |∫ a in (0:ℝ)..effectiveLinkPhysicalTime D U,
      ∫ b in (0:ℝ)..effectiveLinkPhysicalTime D V,F a b|≤
        ∫ x in (0:ℝ)..U,∫ y in (0:ℝ)..V,G x y := by
  refine effective_proxy_phase_rectangle_majorant hD hU hV ht hs F G hI hO ?_ ?_ hM
  · intro x _
    exact hG.comp (continuous_const.prodMk continuous_id)
  · exact effective_proxy_interval_parametric_continuous G hG hV

#print axioms effective_proxy_phase_rectangle_continuous_majorant
end
end JSP960.TrueFourCycle
