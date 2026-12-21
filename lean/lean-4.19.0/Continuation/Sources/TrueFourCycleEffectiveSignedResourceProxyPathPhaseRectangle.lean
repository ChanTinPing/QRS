module

public import TrueFourCycleEffectiveSignedResourceProxyPathPhaseMajorant
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
open scoped Interval
noncomputable section

/-- Rectangle version for two *distinct* central named marks. The
literal integrand can have discontinuities. Continuity is requested
only for the positive comparator and its inner phase integral. Keep
the two Jacobians on the correct distinct variables. -/
theorem effective_proxy_phase_rectangle_majorant
    {D U V : ℝ} (hD : 0<D) (hU : 0≤U) (hV : 0≤V)
    (ht : effectiveLinkPhysicalTime D U≤1) (hs : effectiveLinkPhysicalTime D V≤1)
    (F G : ℝ→ℝ→ℝ)
    (hI : ∀ a∈Icc 0 (effectiveLinkPhysicalTime D U),
      IntervalIntegrable (F a) volume 0 (effectiveLinkPhysicalTime D V))
    (hO : IntervalIntegrable
      (fun a=>∫ b in (0:ℝ)..effectiveLinkPhysicalTime D V,F a b)
      volume 0 (effectiveLinkPhysicalTime D U))
    (hC : ∀ x∈Icc 0 U,Continuous (G x))
    (hCO : Continuous (fun x=>∫ y in (0:ℝ)..V,G x y))
    (hM : ∀ x∈Icc 0 U,∀ y∈Icc 0 V,
      |F (effectiveLinkPhysicalTime D x) (effectiveLinkPhysicalTime D y)| *
        (Real.exp (2*x)/D)*(Real.exp (2*y)/D)≤G x y) :
    |∫ a in (0:ℝ)..effectiveLinkPhysicalTime D U,
      ∫ b in (0:ℝ)..effectiveLinkPhysicalTime D V,F a b|≤
        ∫ x in (0:ℝ)..U,∫ y in (0:ℝ)..V,G x y := by
  refine effective_proxy_phase_integral_majorant hD hU ht _ _ hO hCO ?_
  intro x hx
  let φ := effectiveLinkPhysicalTime D
  let w := Real.exp (2*x)/D
  have hw : 0≤w := by positivity
  have hφ : Monotone φ := by
    intro a b hab
    unfold φ effectiveLinkPhysicalTime
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) 1
  have hφ0 : φ 0=0 := by simp [φ,effectiveLinkPhysicalTime]
  have hX : φ x∈Icc 0 (φ U) := ⟨hφ0 ▸ hφ hx.1,hφ hx.2⟩
  have H := effective_proxy_phase_integral_majorant hD hV hs
    (fun b=>w*F (φ x) b) (G x) ((hI (φ x) hX).const_mul w) (hC x hx)
    (fun y hy=>by rw [abs_mul,abs_of_nonneg hw,mul_comm w]; exact hM x hx y hy)
  rw [intervalIntegral.integral_const_mul,abs_mul,abs_of_nonneg hw,mul_comm w] at H
  exact H

#print axioms effective_proxy_phase_rectangle_majorant
end
end JSP960.TrueFourCycle
