module

public import TrueFourCycleEffectiveSignedResourceProxyTetraMixedPhaseIntegral
public import TrueFourCycleEffectiveSignedResourceProxyTetraGlobalConversion
import TrueFourCycleEffectiveSignedResourceProxyPhaseChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory intervalIntegral
open scoped BigOperators Classical
noncomputable section

/-- Convert pointwise bounds on a fixed finite literal core roster into
the integrated mixed source in (6). In particular the multiplier of the
neutral brace may be the true bounded read, before any private calibration. -/
theorem effective_proxy_tetra_mixed_roster
    {F : Type*} (R : Finset F) {D u A : ℝ}
    (hD : 0<D) (hu : 0≤u) (hA : 0≤A)
    (ht : effectiveLinkPhysicalTime D u∈Icc (0:ℝ) 1)
    (hR : (R.card:ℝ)≤A*D^3) (Ψ C M : ℝ→F→ℝ)
    (hCont : ∀ x∈R,Continuous (fun s=>Ψ s x) ∧ Continuous (fun s=>C s x) ∧
      Continuous (fun s=>M s x))
    (hΨ : ∀ v∈Icc 0 u,∀ x∈R,
      |Ψ (effectiveLinkPhysicalTime D v) x|≤(1792/D^2)*Real.exp (-u)*(Real.exp (-v))^2*Real.exp u)
    (hC : ∀ v∈Icc 0 u,∀ x∈R,
      |C (effectiveLinkPhysicalTime D v) x|≤(512/D^2)*Real.exp (-v))
    (hM : ∀ v∈Icc 0 u,∀ x∈R,|M (effectiveLinkPhysicalTime D v) x|≤1) :
    (∫ s in (0:ℝ)..effectiveLinkPhysicalTime D u,
         ∑ x∈R,(|Ψ s x|+|M s x*C s x|))/(D*Real.exp (-u))≤
      (2304*A/D)*Real.exp (2*u) := by
  have hm : StrictMono (effectiveLinkPhysicalTime D) := by
    intro x y hxy
    unfold effectiveLinkPhysicalTime
    exact div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.mpr (by linarith)) 1)
      (by positivity)
  refine effective_proxy_tetra_global_mixed_integral hD hu hA _ ?_ ?_
  · exact continuous_finsetSum _ fun x hx=>
      (hCont x hx).1.abs.add (((hCont x hx).2.2.mul (hCont x hx).2.1).abs)
  · intro s hs
    obtain ⟨v,hv,rfl⟩ := effective_proxy_phase_surj hD ⟨hs.1,hs.2.trans ht.2⟩
    have hvu : v≤u := hm.le_iff_le.mp hs.2
    have hv' : v∈Icc 0 u := ⟨hv.1,hvu⟩
    rw [effective_proxy_safe_profile_phase hD hv.1]
    have H := effective_proxy_tetra_global_conversion R hD hv.1 hR (Ψ _) (C _) (M _)
      (hΨ v hv') (hC v hv') (hM v hv')
    refine H.trans_eq ?_
    have hU' : Real.exp (-u)*Real.exp u=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
    have hV' : Real.exp v*Real.exp (-v)=1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    rw [Real.exp_add]
    calc
      _ = (2304*A*D*Real.exp (-v))*(Real.exp (-u)*Real.exp u)*(Real.exp v*Real.exp (-v)) := by ring
      _ = _ := by rw [hU',hV',mul_one,mul_one]

#print axioms effective_proxy_tetra_mixed_roster
end
end JSP960.TrueFourCycle

