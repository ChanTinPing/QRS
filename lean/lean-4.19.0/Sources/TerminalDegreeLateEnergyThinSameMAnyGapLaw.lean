module

public import TerminalDegreeLateEnergyThinSameMPrefixAnyGap
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CriticalQuery.FixedSample
open JSP960.BookSingleSurvival.GlobalRankLaw JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Topology Classical
noncomputable section

theorem prefixC4_predictor_delta_rank_law (n : ℕ) (δ : ℝ) :
    prob (t4RankN n) (fun r=>decide (nativeC4PrefixSuffixMeanRatio n r<2+δ)) =
    prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixC4PredictorRatio n (host (physicalCompleteGraph n) w)<2+δ)) := by
  let T := physicalCompleteOffers n
  let H := lowerCommonSteps n
  let g := physicalCompleteGraph n
  let P (w : PrefixTrace H) := decide (prefixC4PredictorRatio n (host g w)<2+δ)
  exact rank_accepted_prefix_probability T H g (completeInitial_nodup n) P

theorem actual_static_sameM_TV_one_of_prefix_law_C4_gap
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (δ : ℝ) (hδ : 0<δ)
    (hMean : Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixC4PredictorRatio n (host (physicalCompleteGraph n) w)<2+δ))) atTop (𝓝 0)) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) := by
  let δ' := min δ 1
  have hδ' : 0<δ' := lt_min hδ (by norm_num)
  apply actual_static_sameM_TV_one_of_prefix_delta_C4 hInf δ' hδ' (min_le_right _ _)
  have hRank := hMean.congr fun n=>(prefixC4_predictor_delta_rank_law n δ).symm
  apply squeeze_zero' (Eventually.of_forall (fun n=>by
    apply sum_nonneg; intro r hr
    exact mul_nonneg ((t4RankN n).weight_nonneg r hr) (by unfold bit; split <;> norm_num))) _ hRank
  apply Eventually.of_forall
  intro n
  unfold prob
  apply sum_le_sum
  intro r hr
  apply mul_le_mul_of_nonneg_left _ ((t4RankN n).weight_nonneg r hr)
  by_cases hh : nativeC4PrefixSuffixMeanRatio n r<2+δ'
  · have h : nativeC4PrefixSuffixMeanRatio n r<2+δ := hh.trans_le (add_le_add_right (min_le_left δ 1) 2)
    simp [bit,hh,h]
  · simp [bit,hh]; split <;> norm_num

#print axioms actual_static_sameM_TV_one_of_prefix_law_C4_gap
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
