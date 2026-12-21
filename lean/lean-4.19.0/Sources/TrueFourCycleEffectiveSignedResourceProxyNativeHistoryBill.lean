module

public import TrueFourCycleEffectiveSignedResourceProxyNativeAnalyticDeriv
public import TrueFourCycleEffectiveSignedResourceProxyL1AuxBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookPrivateCavity
open scoped Interval Topology BigOperators Classical
noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T] [DecidableEq T]

set_option maxHeartbeats 5800000 in
theorem effective_proxy_native_history_payment (Γ : Catalog (E:=E) (T:=T))
    (hit : E→T→ℝ→ℝ) (Ψ : ℝ→ℝ→E→T→ℝ) (C : ℝ→E→T→ℝ) (x : ℝ→EffectiveProxyState E T)
    {D u : ℝ} (hD : 0<D) (hu : u∈Set.Icc 0 (degreeGateNormHorizon D))
    (hPriv : EffectiveProxyPrivateData Γ hit D)
    (hODE : let P := effectiveProxyMixedSource Ψ
      let K := effectiveProxyNeutralSource C
      let V := fun t e q=>Ψ t t e q
      ∀ t∈Set.Ioo 0 1,HasDerivAt x (effectiveProxyHistoryMask Γ.offers
        (effectiveProxyOrdinaryField Γ.offers Γ.left Γ.right P K V C t (x t))) t)
    (hg0 : x 0=(fun _=>1,fun _ _=>0))
    (hF : ContinuousOn x (Set.Icc 0 1))
    (hZ : let F := effectiveProxyAnalyticOrdinary Γ hit Ψ C x D
      ∀ v∈Icc 0 u,∀ e q,|(F v).2.1 e q|≤1)
    (hZc : let F := effectiveProxyAnalyticOrdinary Γ hit Ψ C x D
      ∀ e q,Continuous (fun v=>(F v).2.1 e q))
    (hDen : let t := effectiveLinkPhysicalTime D u
      ∀ e q,1/2≤1-(x t).2 e q-effectiveProxyNeutralSource C t e q)
    (hRoot : let t := effectiveLinkPhysicalTime D u
      ∀ e,|(x t).1 e/Γ.survive hit e t|≤2) :
    let F := effectiveProxyAnalyticOrdinary Γ hit Ψ C x D
    let z := fun v=>(F v).1.1
    let Z := fun v=>(F v).2.1
    let t := effectiveLinkPhysicalTime D u
    ∀ e,∀ q∈Γ.offers e,|Z u e q-z u e|≤
      4*(|effectiveProxyMixedSource Ψ t e q|/Real.exp (-u)+(8/D)*∫ v in (0:ℝ)..u,
        (|Z v (Γ.left e q) q|+|Z v (Γ.right e q) q|))+4*|effectiveProxyNeutralSource C t e q| := by
  intro F z Z t e q hq
  let g := fun v=>(F v).1.2
  let te := effectiveProxyNativeOnPhase D
  let M := fun v f q=>Γ.omit hit f q (te v)
  let w := fun v=>Real.exp (2*v)/D*(M v (Γ.left e q) q*M v (Γ.right e q) q)
  have hS := (degree_gate_normal_horizon_pos D hD).le
  have hT (v : ℝ) (hv : v∈Icc 0 (degreeGateNormHorizon D)) :
      effectiveProxyNativeOnPhase D v=effectiveLinkPhysicalTime D v := by
    unfold effectiveProxyNativeOnPhase
    rw [effective_core_window_clamp_eq hv]
  have ht := hT u hu
  have hte : Continuous te := by
    apply effective_core_clamp_continuous hS
    unfold effectiveLinkPhysicalTime
    fun_prop
  have hMc (f : E) : Continuous (fun v=>M v f q) := (continuous_omit Γ hit hPriv.hitCont f q).comp hte
  have hw : Continuous w := by
    have hE : Continuous (fun v : ℝ=>Real.exp (2*v)/D) := by fun_prop
    exact hE.mul ((hMc (Γ.left e q)).mul (hMc (Γ.right e q)))
  have hp := effective_proxy_private_physical_bounds Γ hit hD hPriv
  obtain ⟨_,hgc⟩ := effective_proxy_native_closed_coordinates Γ hit x hD hF hPriv.hitCont
    (fun t h e=>(hp t h e).1)
  have hgC : Continuous (fun v=>g v e q) := continuous_pi_iff.mp (continuous_pi_iff.mp hgc e) q
  have hg0' : g 0 e q=0 := by
    have H := (effective_proxy_native_phase_init Γ hit x D hD hPriv.paired hg0).2
    exact congrFun (congrFun H e) q
  have hDg (v : ℝ) (hv : v∈Ioo 0 u) :
      HasDerivAt (fun s=>g s e q) (w v*((1+Z v (Γ.left e q) q)*(1+Z v (Γ.right e q) q)-1)) v := by
    have hv' : v∈Set.Ioo 0 (degreeGateNormHorizon D) := ⟨hv.1,hv.2.trans_le hu.2⟩
    have hEq := hT v ⟨hv'.1.le,hv'.2.le⟩
    have Hd := (effective_proxy_ordinary_analytic_derivative Γ hit Ψ C x hD hPriv hODE hv').2 e q hq
    simpa only [w,M,te,hEq] using Hd
  have hI := effective_proxy_integrate_history hu.1 (fun v=>g v e q) w
    (fun v=>Z v (Γ.left e q) q) (fun v=>Z v (Γ.right e q) q)
    hgC.continuousOn hg0' hw (hZc _ _) (hZc _ _) hDg
  have hW (v : ℝ) (hv : v∈Icc 0 u) : |w v|≤4/D := by
    have hv' : v∈Icc 0 (degreeGateNormHorizon D) := ⟨hv.1,hv.2.trans hu.2⟩
    obtain ⟨_,_,ml,ml'⟩ := (hPriv.bounds v hv' (Γ.left e q)).2.2 q
    obtain ⟨_,_,mr,mr'⟩ := (hPriv.bounds v hv' (Γ.right e q)).2.2 q
    have hEq := hT v hv'
    unfold w M te
    rw [hEq,abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul ml' mr' mr.le (by positivity)) (by positivity)).trans_eq ?_
    have H := effective_proxy_phase_square v
    calc
      _ = (4/D)*(Real.exp (2*v)*(Real.exp (-v))^2) := by ring
      _ = _ := by rw [H,mul_one]
  have hl := (hPriv.bounds u hu e).2.2 q
  let Q := Real.exp (-u)
  let m := Γ.survive hit e t
  let K := effectiveProxyNeutralSource C t e q
  let P := effectiveProxyMixedSource Ψ t e q
  let J := effectiveProxyPrivateHistory Γ hit t e q
  have hJ : J≤1 := hl.2.1.trans (by norm_num)
  have hr := hRoot e
  have hDen₀ : 0<1-(x t).2 e q-K := by linarith [hDen e q]
  have hEqI : (x t).2 e q-J=∫ v in (0:ℝ)..u,w v*((1+Z v (Γ.left e q) q)*(1+Z v (Γ.right e q) q)-1) := by
    simpa only [g,F,effectiveProxyAnalyticOrdinary,effectiveProxyNativeG,ht,t,J] using hI
  have Hb := effective_proxy_aux_local_from_history (h:=P) (Real.exp_pos (-u)) (hPriv.bounds u hu e).1 hr
    hl.1 hJ (hDen e q) hD hu.1 w (fun v=>Z v (Γ.left e q) q) (fun v=>Z v (Γ.right e q) q)
    hw (hZc _ _) (hZc _ _) hW (fun v hv=>hZ v hv _ _) hEqI
  have hM : Γ.omit hit e q t=m/(1-J) :=
    effective_proxy_private_omitted_quotient Γ hit e q t (by linarith [hl.2.1])
  have hE : Z u e q-z u e=(((x t).1 e/m+P/m)*(1-J)/(1-(x t).2 e q-K))-(x t).1 e/m := by
    unfold Z z F effectiveProxyAnalyticOrdinary effectiveProxyNativeZ effectiveProxyOrdinaryOmitted
    rw [ht]
    change ((x t).1 e+P)/(1-(x t).2 e q-K)/(Γ.omit hit e q t)-1-((x t).1 e/m-1)=_
    rw [hM]
    have hm : 0 < m := (show (0:ℝ)<Q/2 by positivity).trans_le (hPriv.bounds u hu e).1
    have hn : 1-J≠0 := by linarith [hl.2.1]
    field_simp [hm.ne',hDen₀.ne',hn]
    ring
  rw [hE]
  exact Hb

#print axioms effective_proxy_native_history_payment
end
end JSP960.TrueFourCycle
