module

public import TrueFourCycleHigherOffSameMOneSided
public import TrueFourCycleAdjacentOffCanonicalSplit
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.CodegreeMomentAssembly
open scoped Topology Classical BigOperators
noncomputable section

/-- Only the independent OFF piece. This is the disabled-catalogue
    product, not the no-disabled-triangle private signed fourth moment
    and not a statement about the realized terminal density. -/
def prefixIndependentOffNormalized (n : ℕ) (g : Graph) : ℝ :=
  let q := nativePrefixMeanDensity n g
  cycleFold (nativeRimIndependentOff (n:=n) (physicalCompleteOffers n) g q) /
    (8*nativeC4DensityCapacity n q)

theorem sameM_prefix_independent_adjacent_exact (n : ℕ) (g : Graph) :
    prefixOrdinaryAdjacentOffNormalized n g =
      prefixIndependentOffNormalized n g+prefixAdjacentTrueNormalized n g := by
  unfold prefixOrdinaryAdjacentOffNormalized prefixIndependentOffNormalized prefixAdjacentTrueNormalized
  exact add_div _ _ _

theorem sameM_prefix_baseline_sector_exact (n : ℕ) (g : Graph) :
    prefixNaturalBaseline n g =
      prefixIndependentOffNormalized n g+prefixAdjacentTrueNormalized n g+
        prefixHigherOffNormalized n g := by
  rw [higher_off_same_density_split,sameM_prefix_independent_adjacent_exact]

/-- Finite-probability interface, still on the original accepted cut.
    The two thresholds can vary independently. No newly chosen
    centering, density shift error, or asymptotic multiplication is
    introduced by taking this sum. -/
theorem sameM_prefix_ordinary_adjacent_lower_tail
    (b c : ℝ)
    (hO : Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixIndependentOffNormalized n (host (physicalCompleteGraph n) w)<b)))
      atTop (𝓝 0))
    (hA : Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixAdjacentTrueNormalized n (host (physicalCompleteGraph n) w)<c)))
      atTop (𝓝 0)) :
    Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixOrdinaryAdjacentOffNormalized n (host (physicalCompleteGraph n) w)<b+c)))
      atTop (𝓝 0) := by
  have h := hO.add hA
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ h
  · unfold prob
    exact sum_nonneg (fun w hw=>mul_nonneg ((prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num))
  · apply Eventually.of_forall
    intro n
    let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
    let g (w : PrefixTrace (lowerCommonSteps n)) := host (physicalCompleteGraph n) w
    let F (w : PrefixTrace (lowerCommonSteps n)) := decide (prefixIndependentOffNormalized n (g w)<b)
    let G (w : PrefixTrace (lowerCommonSteps n)) := decide (prefixAdjacentTrueNormalized n (g w)<c)
    change prob Q _≤prob Q F+prob Q G
    refine (prob_mono_on Q _ (fun w=>F w || G w) ?_).trans (finite_prob_or_bound Q F G)
    intro w _ hw
    have hBad : prefixOrdinaryAdjacentOffNormalized n (g w)<b+c := of_decide_eq_true hw
    rw [sameM_prefix_independent_adjacent_exact] at hBad
    by_cases hF : prefixIndependentOffNormalized n (g w)<b
    · have hF' : F w=true := decide_eq_true hF
      simp only [hF',Bool.true_or]
    · have hG : prefixAdjacentTrueNormalized n (g w)<c := by linarith only [hBad,le_of_not_gt hF]
      have hG' : G w=true := decide_eq_true hG
      simp only [hG',Bool.or_true]

/-- Pointwise identification of the two names for the actual cut and
    its true conditional density forecast. -/
theorem sameM_native_prefix_trace_center_exact (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) :
    t4ActualPrefixTrace n r=nativeC4OriginalPrefix n r ∧
    nativePrefixMeanDensity n (t4ActualPrefixHost n r)=nativeC4PrefixPredictedDensity n r := by
  exact ⟨rfl,rfl⟩

/-- Strict existing pushforward, specialized to the literal independent-OFF
    statistic at the unchanged conditional forecast. -/
theorem sameM_native_prefix_independent_rank_tail_eq (n : ℕ) (b : ℝ) :
    prob (actualRankLaw (physicalCompleteOffers n))
      (fun r=>decide (prefixIndependentOffNormalized n (t4ActualPrefixHost n r)<b)) =
    prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixIndependentOffNormalized n (host (physicalCompleteGraph n) w)<b)) :=
  rank_accepted_prefix_probability (physicalCompleteOffers n) (lowerCommonSteps n)
    (physicalCompleteGraph n) (completeInitial_nodup n)
    (fun w=>decide (prefixIndependentOffNormalized n (host (physicalCompleteGraph n) w)<b))

end
end JSP960.TrueFourCycle
