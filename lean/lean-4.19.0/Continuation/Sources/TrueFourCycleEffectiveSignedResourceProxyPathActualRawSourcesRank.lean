module

public import TrueFourCycleEffectiveSignedResourceProxyPathMixedActualWhole
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedRankGate
public import TrueFourCycleEffectiveSignedResourceProxyPathUnifiedLifetimeOperator

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedRankGate
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedPhysicalCommonPower
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualFromCommon
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open scoped Classical BigOperators Topology
noncomputable section

/-- The actual mixed and signed native slot bills share the same accepted
host and the same full-suffix private law. All three physical roster gates
are pulled back to one literal accepted rank. -/
theorem effective_proxy_actual_raw_sources_rank {v : ℝ} (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ S₀ W : ℕ,
      Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
        (fun r=>decide (effectiveProxySignedRankBad n (max S₀ W) nativeC4CutA v r))) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ (r : ℕ) (ξ : ActualRank (physicalCompleteOffers n)),
      let h := t4ActualPrefixTrace n ξ
      let g := t4ActualPrefixHost n ξ
      let all := physicalCompleteOffers n
      traceGood (t4ActualGood n nativeC4CutA) 0 (physicalCompleteGraph n) h →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      degreeGateStrongPrefix n r nativeC4CutA (lowerCommonSteps n) g →
      ¬effectiveProxySignedRankBad n (max S₀ W) nativeC4CutA v ξ →
      let T := liveProposals all g
      let D := lowerCommonD n
      let os := suffixCatalog all g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      let c := effectiveProxyNativeShortCoefficient
      let W := c*(1+Real.log (n:ℝ))^2
      let P := (4*c+4)*(1+Real.log (n:ℝ))^4
      let Z := 4*(1+(S₀:ℝ)*10^S₀)
      let A := (32*W*P*Z+5376)*(n:ℝ)^v*n+3
      let B := (8*W*P*Z+1536)*(n:ℝ)^v*n+3
      ∃ (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ))
        (law : CutEdge g→Measure ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧ EffectiveProxyPrivateData Γ (extendMap K) D ∧
        (∀ e,IsProbabilityMeasure (law e)) ∧ (∀ e,Continuous (offLifetimeTail (law e))) ∧
        (∀ e t,t∈Set.Icc (0:ℝ) 1 → offLifetimeTail (law e) t=Γ.survive (extendMap K) e t) ∧
        (∀ U∈Icc 0 (degreeGateNormHorizon D),∀ s∈Icc (0:ℝ) (effectiveLinkPhysicalTime D U),
        let t := effectiveLinkPhysicalTime D U
        ((∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeΨ n q.val i h t s|)≤
          A*D*effectiveProxySafeProfile D s) ∧
        ((∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeC n q.val i h s|)≤B*D)) ∧
        (∀ U∈Icc 0 (degreeGateNormHorizon D),
          let t := effectiveLinkPhysicalTime D U
          let H := (n:ℝ)^(1+2*v)+2*(n:ℝ)
          let Y := (n:ℝ)^v*(n:ℝ)
          let X := P*Z*Y*D
          let L := (effectiveProxyMixedRetainedLengths n).card
          ((∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeΨ n q.val i h t t|)≤
            (4*H+12*(L:ℝ)*X/D+5376*Y+9)*D*(Real.exp (-U))^2) ∧
          ((∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeC n q.val i h t|)≤
            (H+3*(L:ℝ)*X/D+1536*Y+9)*D*Real.exp (-U))) := by
  classical
  have ha := native_c4_cut_a_pos
  have hThin : nativeC4CutA/4≤2*sharedCutEta := by
    have H := native_c4_cut_a_thin
    norm_num [sharedCutEta] at H ⊢
    linarith
  obtain ⟨J,S₀,hField⟩:=effective_proxy_actual_unified_lifetime_operator ha hThin hv hvε
    (c:=effectiveProxyNativeShortCoefficient) effective_proxy_native_short_coefficient_nonneg
  obtain ⟨W₀,hCommon⟩ := effective_proxy_signed_physical_common_power ha hThin hv hvε hv S₀
  refine ⟨S₀,W₀,effective_proxy_signed_rank_bad_small (max S₀ W₀) ha hv,?_⟩
  filter_upwards [hField,effective_proxy_mixed_actual_whole ha hThin hv hvε,
    eventually_canonical_native_C4_handoff,hCommon,
    effective_proxy_signed_actual_from_common ha hThin hv hvε] with n hField hWhole hHost hCommon hSigned
  intro r ξ h g all ht4 hGood hG hGate T D os Γ c W P Z A B
  have hEnd : nativeC4Strong n (lowerCommonSteps n) g := by
    change nativeC4Strong n (lowerCommonSteps n) (host (physicalCompleteGraph n) h)
    simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hGood
  have hBase : NativeTerminalEndpoint n nativeC4CutA all g :=
    (hHost _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
  obtain ⟨hW,hK₄,hChord⟩ := effective_proxy_signed_rank_extract ht4 hGate
  have hWheel (k : ℕ) (hk : k<S₀) := hW k (lt_of_lt_of_le hk (le_max_left S₀ W₀))
  obtain ⟨K,law,hK,hPriv,hLawInst,hCont,hLaw,_,hOp,_⟩:=hField r g hG
  refine ⟨K,law,hK,hPriv,hLawInst,hCont,hLaw,
    @hWhole r h hG hGood hBase hBase J S₀ K hK hPriv hOp hWheel hK₄ law hLawInst hLaw,?_⟩
  intro U hU t H Y X L
  have hMass := @hCommon r g hG hBase J K hK hPriv hOp hW hChord.le law hLawInst hCont hLaw U hU
  have hh : (1:ℝ)+v+v=1+2*v := by ring
  rw [hh] at hMass
  have hB := @hSigned r h hG hGood hBase hBase J S₀ K hK hPriv hOp hWheel hK₄ law hLawInst hLaw U hU H hMass
  have hX : X=P*Z*(n:ℝ)^v*(n:ℝ)*D := by unfold X Y; ring
  rw [hX]
  exact hB

#print axioms effective_proxy_actual_raw_sources_rank
end
end JSP960.TrueFourCycle
