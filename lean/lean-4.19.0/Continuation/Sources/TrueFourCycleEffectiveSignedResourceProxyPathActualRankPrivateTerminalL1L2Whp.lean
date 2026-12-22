module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualRankUmbrellaGate
public import TrueFourCycleEffectiveSignedResourceProxyPathActualSquareRate
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

/-- Actual terminal conditional marginal on the accepted prefix versus
the same canonical private field, with a single real-rank bad event of
vanishing probability. This is not yet a four-cycle separation theorem. -/
theorem effective_proxy_actual_rank_private_terminal_l1_l2_whp {v : ℝ}
    (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∃ W r : ℕ,
      Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
        (fun ξ=>decide (effectiveProxyActualPrivateRankBad n r W v ξ))) atTop (𝓝 0) ∧
    ∀ ε>0,∀ᶠ n : ℕ in atTop,∀ ξ : ActualRank (physicalCompleteOffers n),
      ¬effectiveProxyActualPrivateRankBad n r W v ξ →
      let h := t4ActualPrefixTrace n ξ
      let Γ := rawProxyRefCatalog n h
      ∃ K : C(ClockWindow,(RawProxyEdge n h×RawProxyFace n h)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧
        EffectiveProxyPrivateData Γ (extendMap K) (lowerCommonD n) ∧
        ((∑ e : RawProxyEdge n h,
          |mean (suffixLaw (physicalCompleteOffers n) (rawProxyHost n h))
            (fun w=>pind (e.val∈suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w)) -
            Γ.survive (extendMap K) e 1|)≤(n:ℝ)^(1/1000+7/8:ℝ)+4455*(n:ℝ)^(1+4*v)) ∧
        (∑ e : RawProxyEdge n h,
          (mean (suffixLaw (physicalCompleteOffers n) (rawProxyHost n h))
            (fun w=>pind (e.val∈suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w)) -
            Γ.survive (extendMap K) e 1)^2)≤ε*(n:ℝ) := by
  classical
  let c := nativeC4CutA/12
  have hc : 0<c := div_pos native_c4_cut_a_pos (by norm_num)
  have hca : 6*c≤nativeC4CutA := by unfold c; linarith only [native_c4_cut_a_pos]
  have hcw := hca.trans native_c4_cut_a_thin
  have hcm : 6*c≤1/2 := hcw.trans (by norm_num [sharedCutEta])
  obtain ⟨r,hS⟩ := degree_gate_strong_prefix_base_loss hc hca hcw hcm 1 (by norm_num)
  obtain ⟨W,hW,hLocal⟩ := effective_proxy_actual_rank_private_terminal_l2 hv hvε r
  refine ⟨W,r,effective_proxy_actual_private_rank_bad_small hW hS,?_⟩
  intro ε hε
  filter_upwards [hLocal,effective_proxy_actual_square_rate_small hv hvε ε hε] with n hLocal hRate
  intro ξ hSafe h Γ
  let g := physicalCompleteGraph n
  have h₀ : traceGood (t4ActualGood n nativeC4CutA) 0 g h :=
    not_not.mp (fun h=>hSafe (Or.inl h))
  have h₁ : traceGood (degreeGateStrongPrefix n r nativeC4CutA) 0 g h :=
    not_not.mp (fun h=>hSafe (Or.inr (Or.inl h)))
  have h₂ : traceGood (nativeC4Strong n) 0 g h :=
    not_not.mp (fun h=>hSafe (Or.inr (Or.inr (Or.inl h))))
  have hR : ¬effectiveProxySignedRankBad n W nativeC4CutA v ξ :=
    fun h=>hSafe (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hH : nativeRawProxyErrorAmount n h≤(n:ℝ)^(7/8:ℝ) :=
    le_of_not_gt fun h=>hSafe (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hEnd : degreeGateStrongPrefix n r nativeC4CutA (lowerCommonSteps n) (t4ActualPrefixHost n ξ) := by
    change degreeGateStrongPrefix n r nativeC4CutA (lowerCommonSteps n) (host g h)
    simpa only [zero_add] using native_c4_trace_endpoint (degreeGateStrongPrefix n r nativeC4CutA) h h₁
  obtain ⟨K,hK,hPr,hL,hE⟩ := hLocal ξ h₀ h₂ hEnd hR hH
  exact ⟨K,hK,hPr,hL,hE.trans hRate⟩

#print axioms effective_proxy_actual_rank_private_terminal_l1_l2_whp
end
end JSP960.TrueFourCycle
