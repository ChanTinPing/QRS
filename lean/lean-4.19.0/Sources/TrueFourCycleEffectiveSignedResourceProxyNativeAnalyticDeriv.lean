module

public import TrueFourCycleEffectiveSignedResourceProxyNativeAnalytic
public import TrueFourCycleEffectiveSignedResourceProxyL1History
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookPrivateCavity
open scoped Classical BigOperators Interval Topology
noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T] [DecidableEq T]

set_option maxHeartbeats 4800000 in
theorem effective_proxy_ordinary_analytic_derivative (Γ : Catalog (E:=E) (T:=T))
    (hit : E→T→ℝ→ℝ) (Ψ : ℝ→ℝ→E→T→ℝ) (C : ℝ→E→T→ℝ)
    (x : ℝ→EffectiveProxyState E T) {D : ℝ} (hD : 0<D)
    (hPriv : EffectiveProxyPrivateData Γ hit D)
    (hODE : let P := effectiveProxyMixedSource Ψ
      let K := effectiveProxyNeutralSource C
      let V := fun t e q=>Ψ t t e q
      ∀ t∈Set.Ioo 0 1,HasDerivAt x (effectiveProxyHistoryMask Γ.offers
        (effectiveProxyOrdinaryField Γ.offers Γ.left Γ.right P K V C t (x t))) t)
    {u : ℝ} (hu : u∈Set.Ioo 0 (degreeGateNormHorizon D)) :
    let F := effectiveProxyAnalyticOrdinary Γ hit Ψ C x D
    let z := fun v=>(F v).1.1
    let g := fun v=>(F v).1.2
    let Z := (F u).2.1
    let H := (F u).2.2
    let t := effectiveLinkPhysicalTime D u
    let M := fun e q=>Γ.omit hit e q t
    let w := fun e q=>Real.exp (2*u)/D*(M e q*M (Γ.left e q) q*M (Γ.right e q) q/Γ.survive hit e t)
    (∀ e,HasDerivAt (z · e)
      (-(∑ q∈Γ.offers e,w e q*((1+Z e q)*(1+Z (Γ.left e q) q)*(1+Z (Γ.right e q) q)-(1+z u e)))
       -(∑ q∈Γ.offers e,H e q)) u) ∧
    ∀ e,∀ q∈Γ.offers e,HasDerivAt (fun v=>g v e q)
      ((Real.exp (2*u)/D)*(M (Γ.left e q) q*M (Γ.right e q) q)*
        ((1+Z (Γ.left e q) q)*(1+Z (Γ.right e q) q)-1)) u := by
  intro F z g Z H t M w
  have ht := degree_gate_normal_time_interval D u hD hu
  have ht0 : t∈Set.Icc 0 1 := ⟨ht.1.le,ht.2.le⟩
  have hP := effective_proxy_private_physical_bounds Γ hit hD hPriv t ht0
  have hp := effective_proxy_native_phase_rows Γ hit (effectiveProxyMixedSource Ψ)
    (effectiveProxyNeutralSource C) (fun t e q=>Ψ t t e q) C x hPriv.hitCont hPriv.paired hD ht
    (fun e=>(hP e).1.ne') (fun e q=>((hP e).2.2 q).2.ne') (hODE t ht)
  have htEQ (v : ℝ) (hv : v∈Set.Icc 0 (degreeGateNormHorizon D)) :
      effectiveProxyNativeOnPhase D v=effectiveLinkPhysicalTime D v := by
    unfold effectiveProxyNativeOnPhase
    rw [effective_core_window_clamp_eq hv]
  have hT := htEQ u ⟨hu.1.le,hu.2.le⟩
  have hTn : effectiveProxyNativeOnPhase D=ᶠ[𝓝 u] effectiveLinkPhysicalTime D := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact htEQ v ⟨hv.1.le,hv.2.le⟩
  refine ⟨fun e=>?_,fun e q hq=>?_⟩
  · have hf : (z · e)=ᶠ[𝓝 u] fun v=>effectiveProxyNativeZ Γ hit
        (x (effectiveLinkPhysicalTime D v)) (effectiveLinkPhysicalTime D v) e := by
      filter_upwards [hTn] with v hv
      simp only [z,F,effectiveProxyAnalyticOrdinary,hv]
    apply hf.hasDerivAt_iff.mpr
    simpa only [z,F,effectiveProxyAnalyticOrdinary,Z,H,hT,w,M,t,effectiveProxyNativeZ] using hp.1 e
  · have hf : (fun v=>g v e q)=ᶠ[𝓝 u] fun v=>effectiveProxyNativeG Γ hit
        (x (effectiveLinkPhysicalTime D v)) (effectiveLinkPhysicalTime D v) e q := by
      filter_upwards [hTn] with v hv
      simp only [g,F,effectiveProxyAnalyticOrdinary,hv]
    apply hf.hasDerivAt_iff.mpr
    simpa only [ite_eq_left hq,F,effectiveProxyAnalyticOrdinary,Z,hT,t,M,effectiveProxyNativeG] using hp.2 e q

#print axioms effective_proxy_ordinary_analytic_derivative
end
end JSP960.TrueFourCycle
