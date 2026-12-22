module

public import TrueFourCycleEffectiveSignedResourceProxyNonlinearity
public import TrueFourCycleEffectiveLinkTimeRecovered
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 3000000 in
theorem effective_proxy_root_ratio_derivative {T : Type*} (S : Finset T)
    (r m : ℝ→ℝ) (a b c A B C H : T→ℝ)
    {t : ℝ} (hm : m t≠0)
    (ha : ∀ q∈S,a q≠0) (hb : ∀ q∈S,b q≠0) (hc : ∀ q∈S,c q≠0)
    (hr : HasDerivAt r (-(∑ q∈S,(A q*B q*C q+H q))) t)
    (hd : HasDerivAt m (-(∑ q∈S,a q*b q*c q)) t) :
    HasDerivAt (fun u=>r u/m u-1)
      (-(∑ q∈S,(a q*b q*c q/m t)*
        ((A q/a q)*(B q/b q)*(C q/c q)-r t/m t))-(∑ q∈S,H q/m t)) t := by
  convert (hr.div hd hm).sub_const 1 using 1
  simp only [mul_neg,neg_mul,sub_neg_eq_add]
  have hFresh (q : T) (hq : q∈S) :
      (a q*b q*c q/m t)*((A q/a q)*(B q/b q)*(C q/c q)-r t/m t)=
        A q*B q*C q/m t-(a q*b q*c q)*(r t/(m t)^2) := by
    have aq := ha q hq; have bq := hb q hq; have cq := hc q hq
    field_simp [hm, aq, bq, cq]
  rw [sum_congr rfl hFresh,sum_sub_distrib,←sum_div,←sum_mul,←sum_div,sum_add_distrib]
  field_simp [hm]
  ring

set_option maxHeartbeats 3000000 in
theorem effective_proxy_phase_ratio_derivative {T : Type*} (S : Finset T)
    (r m : ℝ→ℝ) (a b c A B C H : T→ℝ)
    {D u : ℝ} (hD : 0<D)
    (hm : m (effectiveLinkPhysicalTime D u)≠0)
    (ha : ∀ q∈S,a q≠0) (hb : ∀ q∈S,b q≠0) (hc : ∀ q∈S,c q≠0)
    (hr : HasDerivAt r (-(∑ q∈S,(A q*B q*C q+H q))) (effectiveLinkPhysicalTime D u))
    (hd : HasDerivAt m (-(∑ q∈S,a q*b q*c q)) (effectiveLinkPhysicalTime D u)) :
    HasDerivAt (fun v=>r (effectiveLinkPhysicalTime D v)/m (effectiveLinkPhysicalTime D v)-1)
      (let t := effectiveLinkPhysicalTime D u
       let p := Real.exp (2*u)/D;
       -(∑ q∈S,(p*(a q*b q*c q/m t))*
        ((A q/a q)*(B q/b q)*(C q/c q)-r t/m t))-(∑ q∈S,p*(H q/m t))) u := by
  have H₁ := effective_proxy_root_ratio_derivative S r m a b c A B C H hm ha hb hc hr hd
  have H₂ := H₁.comp u (effective_link_physical_time_deriv D u hD)
  change HasDerivAt (fun v => r (effectiveLinkPhysicalTime D v) / m (effectiveLinkPhysicalTime D v) - 1) _ u at H₂
  convert H₂ using 1
  simp only [mul_assoc,←mul_sum]
  ring

#print axioms effective_proxy_phase_ratio_derivative
end
end JSP960.TrueFourCycle
