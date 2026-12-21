module

public import TrueFourCycleEffectiveSignedResourceProxyL1History
public import TrueFourCycleEffectiveSignedResourceProxyAuxSum
public import TrueFourCycleEffectiveSignedResourceProxyMixedSlot
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookPrivateCavity
open scoped Classical BigOperators Interval
noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T] [DecidableEq E]

set_option maxHeartbeats 4300000 in
theorem effective_proxy_global_aux_from_mixed (S : T→Finset E) (hS : ∀ q,(S q).card=3)
    (l r : E→T→E) (hL : ∀ e q,e∈S q → l e q∈S q) (hR : ∀ e q,e∈S q → r e q∈S q)
    {D u t A : ℝ} (hD : 1≤D) (hu : u∈Icc 0 (degreeGateNormHorizon D)) (ht : 0≤t) (hA : 0≤A)
    (hN : ∀ e,(((univ : Finset T).filter fun q=>e∈S q).card:ℝ)≤2*D)
    (z : ℝ→E→ℝ) (Z : ℝ→E→T→ℝ)
    (hzc : ∀ e,Continuous (fun v=>z v e)) (hZc : ∀ e q,Continuous (fun v=>Z v e q))
    (Ψ : ℝ→ℝ→E→T→ℝ) (C : ℝ→E→T→ℝ)
    (hΨ : ∀ e q,Continuous (fun s=>Ψ t s e q)) (hC : ∀ e q,Continuous (fun s=>C s e q))
    (hMix : (∑ q,∑ e∈S q,((∫ s in (0:ℝ)..t,|Ψ t s e q|+2*Real.exp (-u)*|C s e q|)/Real.exp (-u)))/D
      ≤ A*Real.exp (2*u)/D)
    (hLocal : ∀ e q,e∈S q→|Z u e q-z u e|≤
      4*(|effectiveProxyMixedSource Ψ t e q|/Real.exp (-u)+(8/D)*∫ v in (0:ℝ)..u,
        (|Z v (l e q) q|+|Z v (r e q) q|))+4*|effectiveProxyNeutralSource C t e q|) :
    let X := fun v=>∑ e,|z v e|
    let Y := fun v=>(∑ q,∑ e∈S q,|Z v e q-z v e|)/D
    Y u≤(8*A/Real.sqrt D)*Real.exp u+(384/D)*∫ v in (0:ℝ)..u,X v+Y v := by
  intro X Y
  have hd : 0<D := zero_lt_one.trans_le hD
  have H := effective_proxy_aux_history_sum S hS hd hu.1 hN z Z hzc hZc l r hL hR
    (fun e q=>|effectiveProxyMixedSource Ψ t e q|/Real.exp (-u))
    (fun e q=>4*|effectiveProxyNeutralSource C t e q|) hLocal
  refine H.trans (add_le_add_right ?_ _)
  have hslot (q : T) (e : E) :
      4*(|effectiveProxyMixedSource Ψ t e q|/Real.exp (-u))+4*|effectiveProxyNeutralSource C t e q|≤
      4*((∫ s in (0:ℝ)..t,|Ψ t s e q|+2*Real.exp (-u)*|C s e q|)/Real.exp (-u)) :=
    effective_proxy_mixed_slot_payment Ψ C e q ht (Real.exp_pos _) (hΨ e q) (hC e q)
  have hs := sum_le_sum fun q (_ : q∈(univ:Finset T))=>sum_le_sum fun e (_ : e∈S q)=>hslot q e
  have hf := div_le_div_of_nonneg_right hs hd.le
  let J := fun q e=>((∫ s in (0:ℝ)..t,|Ψ t s e q|+2*Real.exp (-u)*|C s e q|)/Real.exp (-u))
  have hBoth : (∑ q,∑ e∈S q,4*J q e)=4*(∑ q,∑ e∈S q,J q e) := by
    simp_rw [←Finset.mul_sum]
  change (∑ q,∑ e∈S q,(4*(|effectiveProxyMixedSource Ψ t e q|/Real.exp (-u))+4*|effectiveProxyNeutralSource C t e q|))/D
    ≤ (∑ q,∑ e∈S q,4*J q e)/D at hf
  rw [hBoth,mul_div_assoc] at hf
  have hg := mul_le_mul_of_nonneg_left (effective_proxy_global_mixed_scale hD hA hu hMix) (by norm_num : (0:ℝ)≤4)
  exact hf.trans (hg.trans_eq (show 4*(2*A/Real.sqrt D*Real.exp u)=(8*A/Real.sqrt D)*Real.exp u by ring))

#print axioms effective_proxy_global_aux_from_mixed
end
end JSP960.TrueFourCycle
