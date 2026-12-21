module

public import TrueFourCycleEffectiveSignedResourceProxyPathArmNormalized
public import TrueFourCycleEffectiveSignedResourceProxyPathArmJointContinuity
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
open scoped Interval
noncomputable section

/-- Equality only on the physically queried interval suffices.
Consequently a continuous extension of a calibrated tail may be
used for the phase calculation without pretending that a sentinel
atom in a literal lifetime has disappeared. -/
theorem effective_proxy_arm_convolution_local_congr
    {k : ℕ} (f g : Fin k→ℝ→ℝ) {a b : ℝ} (hab : a≤b)
    (h : ∀ i t,t∈Icc a b→f i t=g i t) :
    effectiveArmOrderedConvolution f a b=effectiveArmOrderedConvolution g a b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [effectiveArmOrderedConvolution]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    dsimp only
    rw [h 0 x hx,ih (fun i=>f i.succ) (fun i=>g i.succ) hx.1
      (fun i s hs=>h i.succ s ⟨hs.1,hs.2.trans hx.2⟩)]

#print axioms effective_proxy_arm_convolution_local_congr
end
end JSP960.TrueFourCycle
