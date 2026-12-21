module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualShortCfg
public import TrueFourCycleEffectiveSignedResourceProxyPathCanonicalPortSameField
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeCellRebase
public import TrueFourCycleEffectiveSignedResourceProxyPathTrimActualScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.FirstMoment
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 9000000 in
/-- On the actual short-prefix roster there is one common depth-map
limit for all seeds. The finite selected config, its exact horizons,
and the port-product power are derived, not left as pointwise
assumptions. The named passive factor stays in the positive bill. -/
theorem effective_proxy_actual_short_path_rebase {a v c : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) (hc : 0≤c) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ h : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) h
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      let all := physicalCompleteOffers n
      let os := suffixCatalog all g
      let D := lowerCommonD n
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      let q := nativeTerminalDepth n
      let δ := 61481*((n:ℝ)^(-sharedCutEta/2)/Real.sqrt D)
      1≤D →
      ∃ K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧ EffectiveProxyPrivateData Γ (extendMap K) D ∧
        ∀ (P : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (P e)],
          (∀ e s,s∈Icc (0:ℝ) 1 → offLifetimeTail (P e) s=Γ.survive (extendMap K) e s) →
        ∀ (T : Offer) (L z : ℕ) (xs : Fin (L+1)↪ℕ)
          (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ),
          Eligible g T → (OwnedMarkedCore.cone z L xs).valid T g (roots 0).val →
          (L:ℝ)+1≤c*(1+Real.log (n:ℝ))^2 →
          let os' := seedDisabledCatalog all g T
          let ban := nativeLongConeBan os' (conePathCore z xs)
          let t' := nativeConeCanonicalHorizons roots t z xs
          (∀ j,t' j∈Icc (0:ℝ) 1) →
        ∀ (u : GraphVertex g),u.val=z →
        ∀ (p : Fin (L+1)↪effectivePhysicalSpoke g u),
          (∀ j,offEndpoint u.val (p j).1.1=xs j) →
          ∃ y,canonicalNativeLongOrdinaryCfg n T L z xs t' h=some y ∧ y.t=t' ∧
            let μ := fun _ : Fin L=>clockMeasure
            let A := fun j=>nativeEffectivePortLifeLaw (os:=os') (B:=2*q) ban (q/2-1)
              (nativePathPort (NativeConeCfg.spoke y) (NativeConeCfg.rim y) j)
            let R := effectiveLabelPathLifetimes p (fun e=>P e.1) (effectiveProxyFullRimLaw g u P)
            let x := offLifetimeTail (P y.e₂) (t' 2)
            let b := 2*(Fintype.card (EffectivePathLifeKey L):ℝ)*δ*(1+δ)+2*δ
            |nativeConeCanonicalEffectiveCell n T z xs roots t h-
              x*effectiveProxyPathCovariance μ R (t' 0) (t' 1)|≤
              x*(((1+δ)*b+δ)*effectiveProxyPositiveMainBill μ R (t' 0) (t' 1)+
                (1+δ)*effectiveProxyIndepOverlapBill μ A (t' 0) (t' 1)+
                (1+2*δ)*effectiveProxyIndepOverlapBill μ R (t' 0) (t' 1)) := by
  filter_upwards [effective_proxy_actual_short_cfg_eventually hc,
    effective_proxy_canonical_cone_ports_same_field ha haε hv hvε hc,
    effective_proxy_short_trim_scalar_eventually hc] with n hCfg hField hSmall
  intro r h g hg hGood all os D Γ q δ hD
  obtain ⟨K,hK,hPriv,hPorts⟩ := hField r h hg
  refine ⟨K,hK,hPriv,?_⟩
  intro P hP hLaw T L z xs roots t hT hValid hShort os' ban t' ht u hu p hp
  have hL : (L:ℝ)≤c*(1+Real.log (n:ℝ))^2 := by linarith only [hShort]
  obtain ⟨hlen,y,hy,hyt⟩ := hCfg T L z xs (roots 0) t' h hGood hValid hL
  have hδ : 0≤δ := by unfold δ; positivity
  have hDpos : 0<D := zero_lt_one.trans_le hD
  have hRel (e : CutEdge g) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      |offLifetimeTail (nativeEffectivePortLifeLaw (os:=os') (B:=2*q) ban (q/2-1) e) s-
        offLifetimeTail (P e) s|≤δ*offLifetimeTail (P e) s := by
    have hm := (effective_proxy_private_physical_bounds Γ (extendMap K) hDpos hPriv s hs e).1
    have hp := hPorts T L z xs t' hShort y hy e s hs
    let z := offLifetimeTail (nativeEffectivePortLifeLaw (os:=os') (B:=2*q) ban (q/2-1) e) s
    let m := Γ.survive (extendMap K) e s
    change |z/m-1|≤δ at hp
    have hEq : z/m-1=(z-m)/m := by rw [sub_div,div_self hm.ne']
    rw [hEq,abs_div,abs_of_pos hm] at hp
    rw [hLaw e s hs]
    exact (div_le_iff₀ hm).1 hp
  have h0 : (0:ℝ)∈Icc 0 (degreeGateNormHorizon D) := by
    refine ⟨le_rfl,?_⟩
    unfold degreeGateNormHorizon
    exact div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hS : (2*(L:ℝ)+5)*δ≤1/2 := (hSmall L hL hD h0).1
  have hC : Fintype.card (EffectivePathLifeKey L)=2*L+1 := by
    simp only [EffectivePathLifeKey,Fintype.card_sum,Fintype.card_fin]
    omega
  have hC' : (Fintype.card (EffectivePathLifeKey L):ℝ)≤2*(L:ℝ)+5 := by
    rw [hC]
    push_cast
    linarith
  have hPow := (effective_proxy_trim_count_budget
    (k:=Fintype.card (EffectivePathLifeKey L)) (by omega) hδ
    ((mul_le_mul_of_nonneg_right hC' hδ).trans hS)).1
  refine ⟨y,hy,hyt,?_⟩
  have H := effective_proxy_actual_cell_rebase n T z xs roots t h
    hGood hT hValid hlen y hy u hu p hp P hδ (by rw [hyt]; exact ht) hRel hPow
  simpa only [hyt] using H

#print axioms effective_proxy_actual_short_path_rebase
end
end JSP960.TrueFourCycle
