module

public import TrueFourCycleEffectiveSharedSpokeTimeChange
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section

set_option maxHeartbeats 3500000 in
/-- Exact phase change for a literal heterogeneous arm, before summing
over physical labels. Every chronological transition pays its own
Jacobian. In particular swapping left/right order cannot be hidden
in a symmetry premise on the outside lifetimes. -/
theorem effective_proxy_arm_convolution_phase_exact
    {D : ℝ} (hD : 0<D) {k : ℕ} (w : Fin k→ℝ→ℝ)
    (hc : ∀ i,Continuous (w i)) (a b : ℝ) :
    effectiveArmOrderedConvolution w (effectiveLinkPhysicalTime D a) (effectiveLinkPhysicalTime D b)=
      effectiveArmOrderedConvolution
        (fun j x=>w j (effectiveLinkPhysicalTime D x)*(Real.exp (2*x)/D)) a b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    let φ := effectiveLinkPhysicalTime D
    let f := fun s=>w 0 s*effectiveArmOrderedConvolution (fun j : Fin k=>w j.succ) (φ a) s
    have hF : Continuous f :=
      (hc 0).mul (effective_arm_convolution_continuous _ (fun j=>hc j.succ) _)
    have H := intervalIntegral.integral_comp_mul_deriv (f:=φ)
      (f':=fun x=>Real.exp (2*x)/D) (a:=a) (b:=b) (g:=f)
      (fun x _=>effective_link_physical_time_deriv D x hD) (by fun_prop) hF
    change (∫ s in φ a..φ b,f s)=_
    rw [←H,effectiveArmOrderedConvolution]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [f, φ, Function.comp_apply]
    rw [ih (fun j : Fin k=>w j.succ) (fun j=>hc j.succ) x]
    ring

#print axioms effective_proxy_arm_convolution_phase_exact
end
end JSP960.TrueFourCycle
