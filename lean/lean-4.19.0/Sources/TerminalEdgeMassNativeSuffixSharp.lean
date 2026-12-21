module

public import TerminalEdgeMassNativeSuffixBiasEndpoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CriticalQuery JSP960.CriticalQuery.Predictable JSP960.CriticalQuery.FixedSample JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation PrefixCompletion GlobalRankLaw IntegerCut JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

theorem native_actual_edge_mass_suffix_predictor_small {a : ℝ} (ha : 0<a) (haγ : a<canonicalBFLGamma)
    (base : Offer) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ=>prob (nativeRankSampleLaw n) (fun w=>decide (ε*(n:ℝ)^(9/8:ℝ) <
      |nativeActualTerminalEdges n w-degreeGateEdgeMassScore n base (t4ActualPrefixHost n w)|)))
      atTop (𝓝 0) := by
  let c := ε/2
  have hc : 0<c := half_pos hε
  have hNoise := canonical_native_actual_terminal_edge_mass_late_noise c hc
  have hMean := native_actual_suffix_mean_bias_small ha haγ base c hc
  have hSum := hNoise.add hMean
  simp only [add_zero] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum (Eventually.of_forall ?_) ?_
  · intro n
    exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
      (by unfold bit; split <;> norm_num)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  let N := (n:ℝ)
  have hN : 1≤N := by dsimp [N]; exact_mod_cast hn
  have hPower : N≤N^(9/8:ℝ) := by
    conv_lhs => rw [←Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  let M (w : OriginalRank n) := nativeActualTerminalEdges n w
  let A (w : OriginalRank n) := nativeTerminalEdgeMassMean n (physicalCompleteOffers n)
    (host (physicalCompleteGraph n) (nativeC4OriginalPrefix n w))
  let P (w : OriginalRank n) := degreeGateEdgeMassScore n base (t4ActualPrefixHost n w)
  have hB (w : OriginalRank n) : degreeGateNativeSuffixMeanBias n base (t4ActualPrefixHost n w) = |A w-P w| := rfl
  change prob (nativeRankSampleLaw n) (fun w=>decide (ε*N^(9/8:ℝ)< |M w-P w|)) ≤
    prob (nativeRankSampleLaw n) (fun w=>decide (c*N≤|M w-A w|))+
    prob (nativeRankSampleLaw n) (fun w=>decide (c*N^(9/8:ℝ)< |A w-P w|))
  unfold prob
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro w hw
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ ((nativeRankSampleLaw n).weight_nonneg w hw)
  by_cases hA : c*N≤|M w-A w|
  · by_cases hB : c*N^(9/8:ℝ)< |A w-P w| <;>
      by_cases hC : ε*N^(9/8:ℝ)< |M w-P w| <;> simp [hA,hB,hC,bit]
  · by_cases hB : c*N^(9/8:ℝ)< |A w-P w|
    · by_cases hC : ε*N^(9/8:ℝ)< |M w-P w| <;> simp [hA,hB,hC,bit]
    · have hC : ¬ ε*N^(9/8:ℝ)< |M w-P w| := by
        have H := abs_add_le (M w-A w) (A w-P w)
        rw [show M w-A w+(A w-P w)=M w-P w by ring] at H
        have hT := mul_le_mul_of_nonneg_left hPower hc.le
        dsimp [c] at *
        linarith only [H,le_of_not_ge (show ¬(ε/2)*N≤|M w-A w| from hA),
          le_of_not_gt (show ¬(ε/2)*N^(9/8:ℝ)< |A w-P w| from hB),hT]
      simp [hA,hB,hC,bit]

#print axioms native_actual_edge_mass_suffix_predictor_small

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
