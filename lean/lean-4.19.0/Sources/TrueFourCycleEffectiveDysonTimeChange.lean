module

public import TrueFourCycleEffectiveNonautonomousDyson
public import TrueFourCycleEffectiveLinkTimeRecovered
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
open scoped BigOperators Interval
noncomputable section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def effectiveLinkPhaseRate (h u : ℝ) : ℝ := Real.exp (2*u)/h

theorem effective_phase_rate_continuous (h : ℝ) : Continuous (effectiveLinkPhaseRate h) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const _

/-- Normalize every Volterra arm with its own physical clock Jacobian,
including when the left/right ordered kernels do not commute. -/
theorem effective_ordered_link_volterra_time_change (right : Bool) {h : ℝ} (hh : 0<h)
    (a b : ℝ) (F f : ℝ→A) (hF : Continuous F) (hf : Continuous f) :
    orderedLinkVolterra right (effectiveLinkPhysicalTime h a) F f (effectiveLinkPhysicalTime h b) =
      orderedLinkVolterra right a (fun u=>effectiveLinkPhaseRate h u • F (effectiveLinkPhysicalTime h u))
        (fun u=>f (effectiveLinkPhysicalTime h u)) b := by
  let q (s : ℝ) := if right then -(f s*F s) else -(F s*f s)
  have hq : Continuous q := by
    cases right
    · change Continuous (-(F * f))
      exact (hF.mul hf).neg
    · change Continuous (-(f * F))
      exact (hf.mul hF).neg
  have hSub := intervalIntegral.integral_deriv_smul_comp
    (a:=a) (b:=b) (f:=effectiveLinkPhysicalTime h) (f':=effectiveLinkPhaseRate h) (g:=q)
    (fun s _=>effective_link_physical_time_deriv h s hh)
    (effective_phase_rate_continuous h).continuousOn hq
  change (∫ s in effectiveLinkPhysicalTime h a..effectiveLinkPhysicalTime h b,q s) = _
  rw [←hSub]
  cases right
  · simp [orderedLinkVolterra,q,Function.comp_apply,smul_neg]
  · simp [orderedLinkVolterra,q,Function.comp_apply,smul_neg]

theorem effective_ordered_link_dyson_time_change (right : Bool) {h : ℝ} (hh : 0<h)
    (a : ℝ) (F f : ℝ→A) (hF : Continuous F) (hf : Continuous f) (j : ℕ) (b : ℝ) :
    orderedLinkDyson right (effectiveLinkPhysicalTime h a) F f j (effectiveLinkPhysicalTime h b) =
      orderedLinkDyson right a (fun u=>effectiveLinkPhaseRate h u • F (effectiveLinkPhysicalTime h u))
        (fun u=>f (effectiveLinkPhysicalTime h u)) j b := by
  induction j generalizing b with
  | zero => rfl
  | succ j ih =>
    rw [orderedLinkDyson,orderedLinkDyson,effective_ordered_link_volterra_time_change right hh a b F _
      hF (orderedLinkDyson_continuous right (effectiveLinkPhysicalTime h a) F f hF hf j)]
    congr 1
    funext u
    exact ih u

#print axioms effective_ordered_link_dyson_time_change
end
end JSP960.TrueFourCycle
