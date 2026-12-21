module

public import TrueFourCycleEffectiveSignedResourceProxyClosedCoordinates
@[expose] public section

namespace JSP960.TrueFourCycle
open Set JSP960.BookPrivateCavity
open scoped Classical
noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T] [DecidableEq T]

def effectiveProxyNativeOnPhase (D u : ℝ) : ℝ :=
  effectiveLinkPhysicalTime D (degreeGateWindowClamp (degreeGateNormHorizon D) u)

def effectiveProxyNativeClippedRead (Γ : Catalog (E:=E) (T:=T)) (hit : E→T→ℝ→ℝ)
    (x : ℝ→EffectiveProxyState E T) (P K : ℝ→E→T→ℝ) (ρ D u : ℝ) (e : E) (q : T) : ℝ :=
  let t := effectiveProxyNativeOnPhase D u
  effectiveProxyMovingOmitted (fun t e=>Γ.survive hit e t) (effectiveProxyPrivateHistory Γ hit)
    P K ρ t (x t) e q

omit [Fintype E] [Fintype T] in
theorem effective_proxy_native_clipped_read_in_box (Γ : Catalog (E:=E) (T:=T)) (hit : E→T→ℝ→ℝ)
    (x : ℝ→EffectiveProxyState E T) (P K : ℝ→E→T→ℝ) (ρ D u : ℝ)
    (hBox : let t := effectiveProxyNativeOnPhase D u
      effectiveProxyInBox (fun t e=>Γ.survive hit e t) (effectiveProxyPrivateHistory Γ hit) ρ t (x t))
    (e : E) (q : T) :
    let t := effectiveProxyNativeOnPhase D u
    effectiveProxyNativeClippedRead Γ hit x P K ρ D u e q=effectiveProxyOrdinaryOmitted P K t (x t) e q := by
  intro t
  unfold effectiveProxyNativeClippedRead
  change effectiveProxyMovingOmitted (fun t e=>Γ.survive hit e t) (effectiveProxyPrivateHistory Γ hit)
    P K ρ t (x t) e q=_
  unfold effectiveProxyMovingOmitted effectiveProxyOrdinaryOmitted
    effectiveProxyMovingRoot effectiveProxyMovingHistory
  exact congr (congrArg HDiv.hDiv (congrArg (fun y=>y+P t e q) (effective_proxy_clip_id
    (hBox.1 e).1 (hBox.1 e).2)))
    (congrArg (fun y=>1-y-K t e q) (effective_proxy_clip_id (hBox.2 e q).1 (hBox.2 e q).2))

set_option maxHeartbeats 5000000 in
omit [Fintype E] [Fintype T] in
theorem effective_proxy_native_clipped_read_cont (Γ : Catalog (E:=E) (T:=T)) (hit : E→T→ℝ→ℝ)
    (x : ℝ→EffectiveProxyState E T) (P K : ℝ→E→T→ℝ) {ρ D : ℝ}
    (hD : 0<D) (hρ : 0≤ρ) (hx : ContinuousOn x (Icc 0 1)) (hh : ∀ e q,Continuous (hit e q))
    (hP : ∀ e q,ContinuousOn (fun t=>P t e q) (Icc 0 1))
    (hK : ∀ e q,ContinuousOn (fun t=>K t e q) (Icc 0 1))
    (hDen : ∀ t∈Icc (0:ℝ) 1,∀ e q,effectiveProxyPrivateHistory Γ hit t e q+ρ+K t e q≤1/2) :
    ∀ e q,Continuous (fun u=>effectiveProxyNativeClippedRead Γ hit x P K ρ D u e q) := by
  let S := degreeGateNormHorizon D
  let t := effectiveProxyNativeOnPhase D
  have hS := (degree_gate_normal_horizon_pos D hD).le
  have hTu (w : ℝ) : t w∈Icc 0 1 :=
    effective_proxy_phase_in_closed_unit hD (effective_core_window_clamp_mem hS w)
  have ht : Continuous t := by
    apply effective_core_clamp_continuous hS
    unfold effectiveLinkPhysicalTime
    fun_prop
  have hX := hx.comp_continuous ht hTu
  intro e q
  have ha := (continuous_pi_iff.mp (continuous_fst.comp hX)) e
  have hb := (continuous_pi_iff.mp ((continuous_pi_iff.mp (continuous_snd.comp hX)) e)) q
  have hmc : Continuous (fun w=>Γ.survive hit e (t w)) := by
    unfold Catalog.survive
    exact continuous_finset_prod _ fun j _=>continuous_const.sub ((hh e j).comp ht)
  have hJc := (effective_proxy_private_history_continuous Γ hit hh e q).comp ht
  have hRoot : Continuous (fun w=>effectiveProxyMovingRoot (fun s e=>Γ.survive hit e s) ρ (t w) (x (t w)) e) := by
    unfold effectiveProxyMovingRoot effectiveProxyClip
    exact (continuous_const.mul hmc).max ((continuous_const.mul hmc).min ha)
  have hHist : Continuous (fun w=>effectiveProxyMovingHistory (effectiveProxyPrivateHistory Γ hit) ρ (t w) (x (t w)) e q) := by
    unfold effectiveProxyMovingHistory effectiveProxyClip
    exact (hJc.sub continuous_const).max ((hJc.add continuous_const).min hb)
  unfold effectiveProxyNativeClippedRead effectiveProxyMovingOmitted
  have hNum := hRoot.add ((hP e q).comp_continuous ht hTu)
  have hDenc := ((continuous_const (y:=(1:ℝ))).sub hHist).sub ((hK e q).comp_continuous ht hTu)
  apply hNum.div hDenc
  intro w
  have H : effectiveProxyMovingHistory (effectiveProxyPrivateHistory Γ hit) ρ (t w) (x (t w)) e q≤
      effectiveProxyPrivateHistory Γ hit (t w) e q+ρ :=
    (effective_proxy_clip_bounds (x:=(x (t w)).2 e q) (show effectiveProxyPrivateHistory Γ hit (t w) e q-ρ≤
      effectiveProxyPrivateHistory Γ hit (t w) e q+ρ by linarith)).2
  have Hd := hDen (t w) (hTu w) e q
  exact ne_of_gt (by change 0<1-effectiveProxyMovingHistory (effectiveProxyPrivateHistory Γ hit) ρ (t w) (x (t w)) e q-K (t w) e q; linarith)

#print axioms effective_proxy_native_clipped_read_in_box
#print axioms effective_proxy_native_clipped_read_cont
end
end JSP960.TrueFourCycle
