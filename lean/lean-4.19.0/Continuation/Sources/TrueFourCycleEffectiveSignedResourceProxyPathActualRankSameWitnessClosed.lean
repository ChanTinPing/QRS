module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualRankSameWitness
public import TrueFourCycleEffectiveSignedResourceProxyPathLocalActualSource
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter Matrix MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

/-- The actual literal accepted-prefix proxy with verified mathematical
local and global inputs in source form. This endpoint is conditional only
on the true prefix/rank guards at the fixed triple threshold. -/
theorem effective_proxy_actual_rank_same_witness {v : ℝ} (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) (r : ℕ) :
    ∃ W : ℕ,
      Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
        (fun r=>decide (effectiveProxySignedRankBad n W nativeC4CutA v r))) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop,∀ ξ : ActualRank (physicalCompleteOffers n),
      let h := t4ActualPrefixTrace n ξ
      let g := t4ActualPrefixHost n ξ
      traceGood (t4ActualGood n nativeC4CutA) 0 (physicalCompleteGraph n) h →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      degreeGateStrongPrefix n r nativeC4CutA (lowerCommonSteps n) g →
      ¬effectiveProxySignedRankBad n W nativeC4CutA v ξ →
      let T := liveProposals (physicalCompleteOffers n) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let Γ := physicalCatalog g T hw
      let D := lowerCommonD n
      let Ξ := effectiveProxyLiteralCatalogueSources n h
      let U := effectiveProxyMixedSource Ξ.1
      let V := effectiveProxyNeutralSource Ξ.2
      let Ψ₀ := fun t e q=>Ξ.1 t t e q
      ∃ (K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ))
        (x : ℝ→EffectiveProxyState (CutEdge g) (CutFace T)),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧ EffectiveProxyPrivateData Γ (extendMap K) D ∧
        x 0=(fun _=>1,fun _ _=>0) ∧ ContinuousOn x (Icc 0 1) ∧
        (∀ t∈Set.Ioo (0:ℝ) 1,HasDerivAt x (effectiveProxyHistoryMask Γ.offers
          (effectiveProxyOrdinaryField Γ.offers Γ.left Γ.right U V Ψ₀ Ξ.2 t (x t))) t) ∧
        (∀ t∈Icc (0:ℝ) 1,
          max ‖effectiveProxyNativeZ Γ (extendMap K) (x t) t‖
            ‖effectiveProxyNativeG Γ (extendMap K) (x t) t‖≤D^(-(1/4):ℝ)/2 ∧
          (∀ e,(x t).1 e∈Icc 0 (2*effectiveLinkPhysicalProfile D t)) ∧
          (∀ e q,effectiveProxyOrdinaryOmitted U V t (x t) e q∈
            Icc 0 (2*effectiveLinkPhysicalProfile D t)) ∧
          ∀ e q,1/2≤1-(x t).2 e q-V t e q) ∧
        ∀ t∈Icc (0:ℝ) 1,
          (∑ e,|(x t).1 e-Γ.survive (extendMap K) e t|)≤4455*(n:ℝ)^(1+4*v) := by
  classical
  obtain ⟨W,hGate,hWindow⟩ := effective_proxy_actual_rank_same_witness_from_local hv hvε
  refine ⟨W,hGate,?_⟩
  filter_upwards [hWindow,eventually_effective_proxy_actual_local_source_fixed_triple hv hvε r]
    with n hWindow hLoc
  intro ξ h g ht4 hGood hg hSafe T hw Γ D Ξ U V Ψ₀
  obtain ⟨p,hp,hpX,hP⟩ := hLoc h hGood hg
  exact hWindow r ξ ht4 hGood hg hSafe p hp hpX hP

#print axioms effective_proxy_actual_rank_same_witness
end
end JSP960.TrueFourCycle
