module

public import TrueFourCycleEffectiveSignedResourceProxyNativeStopLocal
public import TrueFourCycleEffectiveSignedResourceProxyPhaseChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Set JSP960.BookPrivateCavity
open scoped Classical
noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T] [DecidableEq T]

omit [Fintype E] [Fintype T] in
/-- Global extension of the phase trajectories by holding the two
physical endpoints fixed. Derivatives at interior points are unchanged;
the endpoint comparison is ordinary continuity. -/
theorem effective_proxy_native_closed_coordinates (Γ : Catalog (E:=E) (T:=T))
    (hit : E→T→ℝ→ℝ) (x : ℝ→EffectiveProxyState E T) {D : ℝ} (hD : 0<D)
    (hx : ContinuousOn x (Icc 0 1)) (hh : ∀ e q,Continuous (hit e q))
    (hm : ∀ t∈Icc (0:ℝ) 1,∀ e,0 < Γ.survive hit e t) :
    let S := degreeGateNormHorizon D
    let t := fun u=>effectiveLinkPhysicalTime D (degreeGateWindowClamp S u)
    Continuous (fun u=>effectiveProxyNativeZ Γ hit (x (t u)) (t u)) ∧
    Continuous (fun u=>effectiveProxyNativeG Γ hit (x (t u)) (t u)) := by
  intro S t
  have hS := (degree_gate_normal_horizon_pos D hD).le
  have hPu (w : ℝ) : t w∈Icc 0 1 :=
    effective_proxy_phase_in_closed_unit hD (effective_core_window_clamp_mem hS w)
  have ht : Continuous t := by
    apply effective_core_clamp_continuous hS
    unfold effectiveLinkPhysicalTime
    fun_prop
  have hX := hx.comp_continuous ht hPu
  have ha : Continuous (fun u=>(x (t u)).1) := continuous_fst.comp hX
  have hb : Continuous (fun u=>(x (t u)).2) := continuous_snd.comp hX
  constructor
  · apply continuous_pi
    intro e
    have h : Continuous (Γ.survive hit e) := by
      unfold Catalog.survive
      exact continuous_finset_prod _ fun q _=>continuous_const.sub (hh e q)
    exact (((continuous_pi_iff.mp ha) e).div (h.comp ht) (fun u=>(hm _ (hPu u) e).ne')).sub continuous_const
  · apply continuous_pi
    intro e
    apply continuous_pi
    intro q
    exact ((continuous_pi_iff.mp ((continuous_pi_iff.mp hb) e)) q).sub
      ((effective_proxy_private_history_continuous Γ hit hh e q).comp ht)

#print axioms effective_proxy_native_closed_coordinates
end
end JSP960.TrueFourCycle
