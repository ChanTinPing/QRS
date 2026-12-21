module

public import TerminalDegreeLateEnergyThinSameMPrefixFinish
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CriticalQuery.FixedSample
open JSP960.BookSingleSurvival.GlobalRankLaw JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Topology Classical
noncomputable section

def prefixC4PredictorRatio (n : ℕ) (g : Graph) : ℝ :=
  let T := physicalCompleteOffers n
  let p := 2*nativeTerminalEdgeMassMean n T g/((n:ℝ)*((n:ℝ)-1))
  nativeTerminalC4Mean n T g p/nativeC4DensityCapacity n p

def prefixC4Good (n : ℕ) (g : Graph) : Bool :=
  decide (|prefixC4PredictorRatio n g-8/3|<1/16)

theorem prefixC4_predictor_rank_law (n : ℕ) :
    prob (t4RankN n) (fun r=>decide ((1/16:ℝ)≤|nativeC4PrefixSuffixMeanRatio n r-8/3|)) =
    prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=> !prefixC4Good n (host (physicalCompleteGraph n) w)) := by
  let T := physicalCompleteOffers n
  let H := lowerCommonSteps n
  let g := physicalCompleteGraph n
  let P (w : PrefixTrace H) := !prefixC4Good n (host g w)
  have h := rank_accepted_prefix_probability T H g (completeInitial_nodup n) P
  change prob (actualRankLaw T) _ = _
  refine Eq.trans ?_ h
  apply congrArg (prob (actualRankLaw T))
  funext r
  change decide ((1/16:ℝ)≤|prefixC4PredictorRatio n (host g (nativeC4OriginalPrefix n r))-8/3|) =
    !decide (|prefixC4PredictorRatio n (host g (nativeC4OriginalPrefix n r))-8/3|<1/16)
  by_cases h : |prefixC4PredictorRatio n (host g (nativeC4OriginalPrefix n r))-8/3|<1/16
  · simp only [h,not_le.mpr h,decide_false,decide_true,Bool.not_true]
  · simp only [h,le_of_not_gt h,decide_false,decide_true,Bool.not_false]

theorem actual_static_sameM_TV_one_of_prefix_law_C4
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hMean : Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=> !prefixC4Good n (host (physicalCompleteGraph n) w))) atTop (𝓝 0)) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) := by
  apply actual_static_sameM_TV_one_of_prefix_measurable_suffix_mean hInf
  exact hMean.congr fun n => (prefixC4_predictor_rank_law n).symm

#print axioms actual_static_sameM_TV_one_of_prefix_law_C4
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
