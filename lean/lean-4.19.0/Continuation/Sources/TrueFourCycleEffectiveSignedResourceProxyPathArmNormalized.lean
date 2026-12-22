module

public import TrueFourCycleEffectiveSignedResourceProxyPathArmPhaseExact
public import TrueFourCycleEffectiveSignedResourceProxySourceUnits
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section

/-- A live ordinary transition has two physical survival tails. After
one Jacobian these become the two ratios times the actual D^-1 link
entry. This is a literal ordered identity for heterogeneous slots. -/
theorem effective_proxy_arm_normalized_weight_exact
    {D : ℝ} (hD : 0<D) {k : ℕ} (M R : Fin k→ℝ→ℝ)
    (hM : ∀ i,Continuous (M i)) (hR : ∀ i,Continuous (R i))
    (a b : ℝ) :
    effectiveArmOrderedConvolution (fun j t=>M j t*R j t)
      (effectiveLinkPhysicalTime D a) (effectiveLinkPhysicalTime D b)=
    effectiveArmOrderedConvolution (fun j x=>D⁻¹*
      (Real.exp x*M j (effectiveLinkPhysicalTime D x))*
      (Real.exp x*R j (effectiveLinkPhysicalTime D x))) a b := by
  rw [effective_proxy_arm_convolution_phase_exact hD
    (fun j t => M j t * R j t) (fun i => (hM i).mul (hR i))]
  congr 1
  funext j x
  rw [show 2*x=x+x by ring,Real.exp_add]
  ring

#print axioms effective_proxy_arm_normalized_weight_exact
end
end JSP960.TrueFourCycle
