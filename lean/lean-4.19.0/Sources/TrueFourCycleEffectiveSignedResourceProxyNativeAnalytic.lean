module

public import TrueFourCycleEffectiveSignedResourceProxyNativeClosure
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookPrivateCavity
open scoped Classical BigOperators Interval Topology
noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T] [DecidableEq T]

def effectiveProxyAnalyticOrdinary (Γ : Catalog (E:=E) (T:=T)) (hit : E→T→ℝ→ℝ)
    (Ψ : ℝ→ℝ→E→T→ℝ) (C : ℝ→E→T→ℝ) (x : ℝ→EffectiveProxyState E T)
    (D u : ℝ) :=
  let t := effectiveProxyNativeOnPhase D u
  let xT := x t
  let m := fun e=>Γ.survive hit e t
  let M := fun e q=>Γ.omit hit e q t
  let L := effectiveProxyOrdinaryOmitted (effectiveProxyMixedSource Ψ) (effectiveProxyNeutralSource C) t xT
  let z := effectiveProxyNativeZ Γ hit xT t
  let g := effectiveProxyNativeG Γ hit xT t
  let Z := fun e q=>L e q/M e q-1
  let H := fun e q=>Real.exp (2*u)/D*((Ψ t t e q+L e q*C t e q)/m e)
  ((z,g),(Z,H))

omit [Fintype E] [Fintype T] [DecidableEq T] in
theorem effective_proxy_ordinary_omitted_continuous_on (Ψ : ℝ→ℝ→E→T→ℝ) (C : ℝ→E→T→ℝ)
    (x : ℝ→EffectiveProxyState E T)
    (hψ : ∀ e q,Continuous (fun p : ℝ×ℝ=>Ψ p.1 p.2 e q))
    (hC : ∀ e q,Continuous (fun s=>C s e q))
    (hx : ContinuousOn x (Set.Icc 0 1))
    (hd : ∀ t∈Set.Icc 0 1,∀ e q,0<1-(x t).2 e q-effectiveProxyNeutralSource C t e q) :
    ∀ e q,ContinuousOn
      (fun t=>effectiveProxyOrdinaryOmitted (effectiveProxyMixedSource Ψ) (effectiveProxyNeutralSource C)
        t (x t) e q) (Set.Icc 0 1) := by
  intro e q
  let P := effectiveProxyMixedSource Ψ
  let K := effectiveProxyNeutralSource C
  have hPc : Continuous (fun t=>P t e q) := effective_proxy_mixed_source_continuous Ψ e q (hψ e q)
  have hKc : Continuous (fun t=>K t e q) :=
    effective_proxy_mixed_source_continuous (fun _ s=>C s) e q ((hC e q).comp continuous_snd)
  have hr := (continuousOn_pi.mp (continuous_fst.comp_continuousOn hx)) e
  have hi := (continuousOn_pi.mp ((continuousOn_pi.mp (continuous_snd.comp_continuousOn hx)) e)) q
  exact (hr.add hPc.continuousOn).div ((continuousOn_const.sub hi).sub hKc.continuousOn)
    (fun t ht=>(hd t ht e q).ne')

set_option maxHeartbeats 5000000 in
omit [Fintype E] [Fintype T] in
theorem effective_proxy_ordinary_analytic_continuous (Γ : Catalog (E:=E) (T:=T))
    (hit : E→T→ℝ→ℝ) (Ψ : ℝ→ℝ→E→T→ℝ) (C : ℝ→E→T→ℝ)
    (x : ℝ→EffectiveProxyState E T) {D : ℝ} (hD : 0<D)
    (hψ : ∀ e q,Continuous (fun p : ℝ×ℝ=>Ψ p.1 p.2 e q)) (hC : ∀ e q,Continuous (fun s=>C s e q))
    (hx : ContinuousOn x (Set.Icc 0 1)) (hPriv : EffectiveProxyPrivateData Γ hit D)
    (hd : ∀ t∈Set.Icc 0 1,∀ e q,0<1-(x t).2 e q-effectiveProxyNeutralSource C t e q) :
    Continuous (fun u=>((effectiveProxyAnalyticOrdinary Γ hit Ψ C x D u).1.1)) ∧
    Continuous (fun u=>((effectiveProxyAnalyticOrdinary Γ hit Ψ C x D u).1.2)) ∧
    Continuous (fun u=>((effectiveProxyAnalyticOrdinary Γ hit Ψ C x D u).2.1)) ∧
    Continuous (fun u=>((effectiveProxyAnalyticOrdinary Γ hit Ψ C x D u).2.2)) := by
  have hP := effective_proxy_private_physical_bounds Γ hit hD hPriv
  have hC0 := effective_proxy_ordinary_omitted_continuous_on Ψ C x hψ hC hx hd
  let S := degreeGateNormHorizon D
  let t := effectiveProxyNativeOnPhase D
  have hS : 0≤S := (degree_gate_normal_horizon_pos D hD).le
  have htMem (u : ℝ) : t u∈Set.Icc 0 1 :=
    effective_proxy_phase_in_closed_unit hD (effective_core_window_clamp_mem hS u)
  have htC : Continuous t := by
    apply effective_core_clamp_continuous hS
    unfold effectiveLinkPhysicalTime
    fun_prop
  obtain ⟨hz,hg⟩ := effective_proxy_native_closed_coordinates Γ hit x hD hx hPriv.hitCont
    (fun t ht e=>(hP t ht e).1)
  refine ⟨hz,hg,?_,?_⟩
  · apply continuous_pi
    intro e
    apply continuous_pi
    intro q
    have hM := (continuous_omit Γ hit hPriv.hitCont e q).comp htC
    exact (((hC0 e q).comp_continuous htC htMem).div hM
      (fun u=>((hP _ (htMem u) e).2.2 q).2.ne')).sub continuous_const
  · apply continuous_pi
    intro e
    apply continuous_pi
    intro q
    have hV := (hψ e q).comp (htC.prodMk htC)
    have hL := (hC0 e q).comp_continuous htC htMem
    have hm := (effective_core_survive_continuous Γ hit hPriv.hitCont e).comp htC
    have hE : Continuous (fun u : ℝ=>Real.exp (2*u)/D) := by fun_prop
    exact hE.mul ((hV.add (hL.mul ((hC e q).comp htC))).div hm (fun u=>(hP _ (htMem u) e).1.ne'))

#print axioms effective_proxy_ordinary_analytic_continuous
end
end JSP960.TrueFourCycle
