module

public import TrueFourCycleEffectiveSignedResourceProxyClosedOmitted
public import TrueFourCycleEffectiveSignedResourceProxyCoreInputs
public import TrueFourCycleEffectiveSignedResourceProxyBootstrapNumbers
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookPrivateCavity
open scoped Classical BigOperators Interval
noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T] [DecidableEq T]

/-- Literal native local data, established on the actual strong-prefix
catalogue by the private-margin theorem. -/
structure EffectiveProxyPrivateData (Γ : Catalog (E:=E) (T:=T)) (hit : E→T→ℝ→ℝ) (D : ℝ) : Prop where
  hitCont : ∀ e q,Continuous (hit e q)
  paired : Γ.pairedOnUnit hit
  bounds : ∀ u∈Set.Icc 0 (degreeGateNormHorizon D),∀ e,
      let t := effectiveLinkPhysicalTime D u
      let Q := Real.exp (-u)
      let m := Γ.survive hit e t
      Q/2≤ m ∧ m≤(5/4)*Q ∧
      ∀ q,0≤effectiveProxyPrivateHistory Γ hit t e q ∧
        effectiveProxyPrivateHistory Γ hit t e q≤1/16 ∧
        0<Γ.omit hit e q t ∧ Γ.omit hit e q t≤2*Q
  rows : ∀ u∈Set.Icc 0 (degreeGateNormHorizon D),∀ e,
      let t := effectiveLinkPhysicalTime D u
      let M := fun f q=>Γ.omit hit f q t
      let W := fun q=>Real.exp (2*u)/D*(M e q*M (Γ.left e q) q*M (Γ.right e q) q/Γ.survive hit e t)
      (∀ q∈Γ.offers e,0≤W q) ∧ (∑ q∈Γ.offers e,W q)≤21/20

omit [Fintype E] [Fintype T] in
theorem effective_proxy_private_physical_bounds (Γ : Catalog (E:=E) (T:=T)) (hit : E→T→ℝ→ℝ)
    {D : ℝ} (hD : 0<D) (h : EffectiveProxyPrivateData Γ hit D) :
    ∀ t∈Set.Icc (0:ℝ) 1,∀ e,0<Γ.survive hit e t ∧ Γ.survive hit e t≤2 ∧
      ∀ q,effectiveProxyPrivateHistory Γ hit t e q≤1/16 ∧ 0<Γ.omit hit e q t := by
  intro t ht e
  obtain ⟨u,hu,rfl⟩ := effective_proxy_phase_surj hD ht
  have H := h.bounds u hu e
  have hQ : Real.exp (-u)≤1 := Real.exp_le_one_iff.mpr (by linarith only [hu.1])
  exact ⟨(by positivity : 0<Real.exp (-u)/2).trans_le H.1, H.2.1.trans (by linarith),
    fun q=>⟨(H.2.2 q).2.1,(H.2.2 q).2.2.1⟩⟩

omit [Fintype E] [Fintype T] in
theorem effective_proxy_native_phase_init (Γ : Catalog (E:=E) (T:=T)) (hit : E→T→ℝ→ℝ)
    (x : ℝ→EffectiveProxyState E T) (D : ℝ) (hD : 0<D) (hp : Γ.pairedOnUnit hit)
    (h0 : x 0=(fun _=>1,fun _ _=>0)) :
    effectiveProxyNativeZ Γ hit (x (effectiveProxyNativeOnPhase D 0)) (effectiveProxyNativeOnPhase D 0)=0 ∧
    effectiveProxyNativeG Γ hit (x (effectiveProxyNativeOnPhase D 0)) (effectiveProxyNativeOnPhase D 0)=0 := by
  have H : effectiveProxyNativeOnPhase D 0=0 := by
    unfold effectiveProxyNativeOnPhase
    rw [effective_core_window_clamp_eq ⟨le_rfl,(degree_gate_normal_horizon_pos D hD).le⟩]
    exact degree_gate_normal_time_zero D
  constructor
  · rw [H,h0]
    have h := effective_proxy_private_root_zero Γ hit hp
    funext e
    have hh := congrFun h e
    simp [effectiveProxyNativeZ,hh]
  · rw [H,h0]
    unfold effectiveProxyNativeG
    rw [effective_proxy_private_history_zero Γ hit hp]
    funext e q
    simp

#print axioms effective_proxy_private_physical_bounds
end
end JSP960.TrueFourCycle
