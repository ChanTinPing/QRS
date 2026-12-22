module

public import TrueFourCycleTerminalCoefficientFromSectors
public import TrueFourCycleRestoreActualTwoSided
public import TrueFourCycleAdjacentNativeLocalBoxAllTail
public import TrueFourCycleHigherOffNativeAbsTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

/-- Terminal coefficient transfer with the restoration, adjacent, and
higher-or-opposite inputs supplied by their actual same-prefix theorems. -/
theorem actual_rank_C4_error_tail_of_native_independent_off
    (hIndependent : ∀ η : ℝ, 0<η → Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (η≤|prefixNaturalIndependentOff n
        (host (physicalCompleteGraph n) w)|))) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → Tendsto (fun n=>prob (t4RankN n) (fun r=>
      decide (ε≤nativeRankC4Error n r))) atTop (𝓝 0) := by
  apply actual_rank_C4_error_tail_of_four_sector_limits
  intro j η hη
  fin_cases j
  · simpa [prefixC4Sector,prefixC4SectorTarget] using
      (original_jsp960_restore_eight_thirds_absolute_tail η hη)
  · simpa [prefixC4Sector,prefixC4SectorTarget] using (hIndependent η hη)
  · refine (native_adjacent_true_local_box_tail η hη).congr' (Eventually.of_forall fun n => ?_)
    apply congrArg (prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)))
    funext w
    apply Bool.decide_congr
    simp [prefixC4Sector,prefixC4SectorTarget,prefixNaturalAdjacentOff,prefixAdjacentTrueNormalized]
  · refine (higher_off_native_normalized_abs_tail η hη).congr' (Eventually.of_forall fun n => ?_)
    apply congrArg (prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)))
    funext w
    apply Bool.decide_congr
    simp [prefixC4Sector,prefixC4SectorTarget,prefixNaturalHighOrOppositeOff,prefixHigherOffNormalized]

#print axioms actual_rank_C4_error_tail_of_native_independent_off
end
end JSP960.TrueFourCycle
