module

public import TrueFourCycleEffectiveSignedResourceProxyGlobalInputs
public import TrueFourCycleEffectiveSignedResourceProxyNativeBoxRoot
public import TrueFourCycleEffectiveSignedResourceProxyNativeDen
public import TrueFourCycleEffectiveSignedResourceProxyNativeHistoryBill
public import TrueFourCycleEffectiveSignedResourceProxyL1PhysicalScale
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory Matrix NormedSpace JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators Topology Interval
noncomputable section

set_option maxHeartbeats 12000000 in
theorem effective_proxy_physical_l1_same_witness
    (g : Graph) (T : Finset Offer) (hw : ∀ t∈T,Eligible g t)
    (K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ))
    (Ψ : ℝ→ℝ→CutEdge g→CutFace T→ℝ) (C₀ : ℝ→CutEdge g→CutFace T→ℝ)
    {D p ρ B N A P δ : ℝ} (hD : 768≤D) (hp : 0≤p) (hρ : 0<ρ) (hρs : 6*ρ≤1/100)
    (hSmall : 144*p≤Real.sqrt D*ρ)
    (hPsmall : p/D^2≤1/8) (hB : 0≤B) (hN : 0≤N) (hA : 0≤A) (hP : 0≤P)
    (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hCon : let r := 78*p/Real.sqrt D
      r≤1 ∧ 384/D≤1/2 ∧ P*(36*r+4*δ)+2*P*24*(384/D)≤1/2)
    (hRows : ∀ e : CutEdge g,((edgeHitChoices T e.val).card:ℝ)≤2*D)
    (hFix : ∀ u∈Set.Icc 0 (degreeGateNormHorizon D),
      ‖exp ((-u) • physicalTransition g T hw D)‖≤P)
    (hα : ∀ e q,Continuous (fun u=>effectiveResourceClampedWeight (physicalCatalog g T hw) K D u e q))
    (hαBand : ∀ u e q,e∈physicalFace g T hw q→
      |effectiveResourceClampedWeight (physicalCatalog g T hw) K D u e q-1|≤δ)
    (hPriv : EffectiveProxyPrivateData (physicalCatalog g T hw) (extendMap K) D)
    (hLoc : EffectiveProxyLocalSource (physicalCatalog g T hw) D p Ψ C₀)
    (hGlob : EffectiveProxyGlobalSource g T hw (extendMap K) D B N A Ψ C₀) :
    let Γ := physicalCatalog g T hw
    let U := effectiveProxyMixedSource Ψ
    let V := effectiveProxyNeutralSource C₀
    let Ψ₀ := fun t e q=>Ψ t t e q
    ∃ x : ℝ→EffectiveProxyState (CutEdge g) (CutFace T), x 0=(fun _=>1,fun _ _=>0) ∧
      ContinuousOn x (Set.Icc 0 1) ∧
      (∀ t∈Set.Ioo 0 1,HasDerivAt x (effectiveProxyHistoryMask Γ.offers
        (effectiveProxyOrdinaryField Γ.offers Γ.left Γ.right U V Ψ₀ C₀ t (x t))) t) ∧
      (∀ t∈Set.Icc (0:ℝ) 1,
        max ‖effectiveProxyNativeZ Γ (extendMap K) (x t) t‖
          ‖effectiveProxyNativeG Γ (extendMap K) (x t) t‖≤ρ/2 ∧
        (∀ e,(x t).1 e∈Set.Icc 0 (2*effectiveLinkPhysicalProfile D t)) ∧
        (∀ e q,effectiveProxyOrdinaryOmitted U V t (x t) e q∈
          Set.Icc 0 (2*effectiveLinkPhysicalProfile D t)) ∧
        ∀ e q, 1/2≤1-(x t).2 e q-V t e q) ∧
      ∀ t∈Set.Icc (0:ℝ) 1,
        (∑ e,|(x t).1 e-Γ.survive (extendMap K) e t|)≤
          (5/2)*P*(B+156*p*N+384*A/Real.sqrt D) := by
  intro Γ U V Ψ₀
  let hit := extendMap K
  let S := degreeGateNormHorizon D
  let ψ := effectiveLinkPhysicalTime D
  let R := fun (q : CutFace T)=>physicalFace g T hw q
  let α := effectiveResourceClampedWeight Γ K D
  let r := 78*p/Real.sqrt D
  have hD₀ : 0<D := by linarith
  have hD₁ : 1≤D := by linarith
  have hr : 0≤r := by unfold r; positivity
  obtain ⟨x,h0,hxc,hODE,hBox,hTimes⟩ :=
    effective_proxy_full_native_window Γ hit Ψ C₀ hD hp hρ hρs hSmall hPriv hLoc
  have hBox₀ (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) := (hBox t ht).1
  have hDen := effective_proxy_native_full_denominator Γ hit C₀ x hD₀ hp hρ.le (by linarith) hPsmall
    hPriv hLoc.cCont hLoc.cCap hBox₀
  obtain ⟨hzc,hgc,hZc,hHc⟩ := effective_proxy_ordinary_analytic_continuous Γ hit Ψ C₀ x hD₀
    hLoc.ψCont hLoc.cCont hxc hPriv (fun t ht e q=>lt_of_lt_of_le (by norm_num) ((hDen t ht).1 e q))
  let F := effectiveProxyAnalyticOrdinary Γ hit Ψ C₀ x D
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : CutEdge g=>ℝ)
  let z₀ := fun u=>(F u).1.1
  let z := fun u=>E.symm (z₀ u)
  let Z := fun u=>(F u).2.1
  let H := fun u=>(F u).2.2
  let G := fun u=>E.symm (fun e=>∑ q∈Γ.offers e,H u e q)
  have hz : Continuous z := E.symm.continuous.comp hzc
  have hG : Continuous G := E.symm.continuous.comp (continuous_pi fun e=>
    continuous_finsetSum _ fun q _=>continuous_pi_iff.mp (continuous_pi_iff.mp hHc e) q)
  have hz0 : z 0=0 := by
    change E.symm (effectiveProxyNativeZ Γ hit (x (effectiveProxyNativeOnPhase D 0)) (effectiveProxyNativeOnPhase D 0))=0
    rw [(effective_proxy_native_phase_init Γ hit x D hD₀ hPriv.paired h0).1,map_zero]
  have hTe (u : ℝ) (hu : u∈Set.Icc 0 S) : effectiveProxyNativeOnPhase D u=ψ u := by
    unfold effectiveProxyNativeOnPhase
    rw [effective_core_window_clamp_eq hu]
  have hZ (u : ℝ) (hu : u∈Set.Icc 0 S) (e : CutEdge g) (q : CutFace T) :
      |Z u e q|≤(13*p/D^2)*Real.exp (3*u) := by
    simpa only [Z,F,effectiveProxyAnalyticOrdinary,hTe u hu] using (hTimes u hu).2 e q
  have hZa (u : ℝ) (hu : u∈Set.Icc 0 S) (e : CutEdge g) (q : CutFace T) : |Z u e q|≤r := by
    have he := (Real.exp_le_exp.mpr (show 3*u≤3*S by linarith only [hu.2])).trans (effective_proxy_phase_cubic_cap hD₁)
    refine (hZ u hu e q).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_)
    unfold r
    have hSQ := Real.sqrt_pos.mpr hD₀
    field_simp [hD₀.ne',hSQ.ne']
    linear_combination (78 * p) * (Real.sq_sqrt hD₀.le)
  have hDer (u : ℝ) (hu : u∈Set.Ioo 0 S) (e : CutEdge g) :
      HasDerivAt (fun v=>z v e) (-(effectiveProxyGateRawIncrement g T hw D α u (Z u) (z u)) e-(G u) e) u := by
    have hu' : u∈Set.Icc 0 S := ⟨hu.1.le,hu.2.le⟩
    have Hd := (effective_proxy_ordinary_analytic_derivative Γ hit Ψ C₀ x hD₀ hPriv hODE hu).1 e
    rw [effective_proxy_gate_raw_row g T hw D α u (Z u) (z u) e]
    let t := ψ u
    let M := fun f q=>Γ.omit hit f q t
    let w := fun q=>Real.exp (2*u)/D*(M e q*M (Γ.left e q) q*M (Γ.right e q) q/Γ.survive hit e t)
    let J := fun q=>(1+Z u e q)*(1+Z u (Γ.left e q) q)*(1+Z u (Γ.right e q) q)-(1+z u e)
    have hEq : (∑ q∈Γ.offers e,(D⁻¹*α u e q)*J q)=∑ q∈Γ.offers e,w q*J q := by
      apply Finset.sum_congr rfl
      intro q _
      exact congrArg (fun s=>s*J q) (effective_proxy_canonical_chart_weight g T hw D K u hu' e q)
    change HasDerivAt (fun v=>z v e)
      (-(∑ q∈Γ.offers e,(D⁻¹*α u e q)*J q)-(∑ q∈Γ.offers e,H u e q)) u
    rw [hEq]
    exact Hd
  have hForce (u : ℝ) (hu : u∈Set.Icc 0 S) :
      effectiveResourceL1 (G u)≤(B+156*p*N)*Real.exp u := by
    let t := ψ u
    let L := effectiveProxyOrdinaryOmitted U V t (x t)
    let m := fun e=>Γ.survive hit e t
    let M := fun e q=>Γ.omit hit e q t
    have hm (e : CutEdge g) : 0 < m e :=
      (effective_proxy_private_physical_bounds Γ hit hD₀ hPriv t (effective_proxy_phase_in_closed_unit hD₀ hu) e).1
    have hM (e : CutEdge g) (q : CutFace T) (_ : q∈Γ.offers e) : 0<M e q := ((hPriv.bounds u hu e).2.2 q).2.2.1
    have HS := effective_proxy_signed_neutral_forcing Γ.offers (Ψ t t) (C₀ t) L M m hD₁ hp hN hu hm hM
      (fun e q _=>(hTimes u hu).2 e q) (hGlob.signed u hu) (hGlob.neutral u hu)
    have hEval (f : CutEdge g → ℝ) (e : CutEdge g) : E.symm f e = f e := rfl
    simpa only [effectiveResourceL1,G,hEval,H,F,effectiveProxyAnalyticOrdinary,hTe u hu,
      t,L,m,U,V,ψ] using HS
  have hRRow (e : CutEdge g) : (((univ : Finset (CutFace T)).filter (fun q=>e∈R q)).card:ℝ)≤2*D := by
    have HH : ((univ : Finset (CutFace T)).filter (fun q=>e∈R q))=Γ.offers e := by
      ext q
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact (mem_physicalFace g T hw q e).trans (mem_physicalCatalog g T hw q e).symm
    rw [HH,degree_gate_physical_offers_card_exact]
    exact hRows e
  have hc (e : CutEdge g) (q : CutFace T) (he : e∈R q) :
      Γ.left e q∈R q ∧ Γ.right e q∈R q := by
    have hh := cutCatalog_children T.attach R (physicalFace_card g T hw) e q he
    change (R q).erase e={Γ.left e q,Γ.right e q} ∧ Γ.left e q≠Γ.right e q at hh
    have hL : Γ.left e q∈(R q).erase e := by rw [hh.1]; simp
    have hR : Γ.right e q∈(R q).erase e := by rw [hh.1]; simp
    exact ⟨Finset.mem_of_mem_erase hL,Finset.mem_of_mem_erase hR⟩
  have hzC (e : CutEdge g) : Continuous (fun u=>z₀ u e) := continuous_pi_iff.mp hzc e
  have hZC (e : CutEdge g) (q : CutFace T) : Continuous (fun u=>Z u e q) :=
    continuous_pi_iff.mp (continuous_pi_iff.mp hZc e) q
  have hy (u : ℝ) (hu : u∈Set.Icc 0 S) :
      let Y := fun v=>(∑ q : CutFace T,∑ e∈R q,|Z v e q-z v e|)/D
      Y u≤(8*A/Real.sqrt D)*Real.exp u+(384/D)*∫ v in (0:ℝ)..u,effectiveResourceL1 (z v)+Y v := by
    have ht := effective_proxy_phase_in_closed_unit hD₀ hu
    have H := effective_proxy_native_history_payment Γ hit Ψ C₀ x hD₀ hu hPriv hODE h0 hxc
      (fun v hv e q=>(hZa v ⟨hv.1,hv.2.trans hu.2⟩ e q).trans hCon.1) hZC
      (hDen (ψ u) ht).1 (hDen (ψ u) ht).2
    exact effective_proxy_global_aux_from_mixed R (physicalFace_card g T hw) Γ.left Γ.right
      (fun e q h=>(hc e q h).1) (fun e q h=>(hc e q h).2) hD₁ hu ht.1 hA hRRow z₀ Z hzC hZC Ψ C₀
      (fun e q=>(hLoc.ψCont e q).comp (continuous_const.prodMk continuous_id))
      hLoc.cCont (hGlob.mixed u hu)
      (fun e q he=>H e q ((mem_physicalCatalog g T hw q e).mpr ((mem_physicalFace g T hw q e).mp he)))
  have hαCap (u : ℝ) (_ : u∈Set.Icc 0 S) (e : CutEdge g) (q : CutFace T) (he : e∈R q) :
      |α u e q|≤2 := by
    have H := (abs_sub (α u e q-1) (-1:ℝ)).trans (add_le_add (hαBand u e q he) (by norm_num : |(-1:ℝ)|≤1))
    simpa only [sub_neg_eq_add,sub_add_cancel] using H.trans (by linarith)
  have hFinal := effective_proxy_l1_charted_endpoint g T hw hD₀ (degree_gate_normal_horizon_pos D hD₀).le
    hP hδ hr hCon.1 (show 0≤B+156*p*N by positivity) hCon.2 hRows hFix α hα hαBand
    hαCap z G Z hz hG hz0 hZC (fun u hu e q _=>hZa u hu e q) hDer hForce hy
  have hRoots := effective_proxy_native_roots_bounded Γ hit x hD₀ hρ.le
    (show ρ≤1/16 by linarith) hPriv hBox₀
  refine ⟨x,h0,hxc,hODE,?_ ,?_⟩
  · exact fun t ht=>⟨hBox₀ t ht,hRoots t ht,(hBox t ht).2,(hDen t ht).1⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := effective_proxy_phase_surj hD₀ ht
  have h := effective_proxy_l1_physical_scale (fun e=>(x (ψ u)).1 e) (fun e=>Γ.survive hit e (ψ u))
    (z₀ u)
    (fun e=>⟨(effective_proxy_private_physical_bounds Γ hit hD₀ hPriv (ψ u) ht e).1,(hPriv.bounds u hu e).2.1⟩)
    (fun e=>by simp only [z₀,F,effectiveProxyAnalyticOrdinary,effectiveProxyNativeZ,hTe u hu])
    (hFinal u hu)
  exact h.trans_eq (by ring)

#print axioms effective_proxy_physical_l1_same_witness
end
end JSP960.TrueFourCycle

