module

public import BookPrivateCavitySameMStaticPositiveT4Degree
public import BookPrivateCavitySameMStaticPositiveT4MomentRate
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.CriticalQuery.FixedSample JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalInvariants JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookSingleSurvival.HistoryExpectation
open scoped Topology
noncomputable section

theorem t4_greedy_mean_degree_lower_power :
    ∀ᶠ n : ℕ in atTop,
      ((n:ℝ)-1)*t4Nominal n*(1-t4SingleRateC*(n:ℝ)^(-t4SingleRateExponent)) ≤
        greedyMean (physicalCompleteOffers n) (removalDegreeReward n)
          (physicalCompleteGraph n).length (physicalCompleteGraph n) := by
  filter_upwards [t4_original_single_positive_power,eventually_ge_atTop (2:ℕ)] with n hn hn2
  have hRank : mean (t4RankN n) (fun r=>removalDegreeReward n
      (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r)) =
        greedyMean (physicalCompleteOffers n) (removalDegreeReward n)
          (physicalCompleteGraph n).length (physicalCompleteGraph n) := by
    simpa only [Finset.toList_toFinset] using! rankOutcome_mean_eq_greedy
      (Fintype.equivFin (JSP960.BookSingleSurvival.Catalog.OfferType (physicalCompleteOffers n).toList)).symm
      (Finset.nodup_toList _) (physicalCompleteGraph n) (Finset.nodup_toList _)
      (removalDegreeReward n) (physicalCompleteGraph n).length le_rfl
  rw [←hRank,t4_rank_mean_degree_eq_marginal n hn2]
  have hR : (2:ℝ)≤n := by exact_mod_cast hn2
  have hp : 0<t4Nominal n := by unfold t4Nominal; positivity
  have hL := (abs_le.mp (hn 0 1 (by omega) (by omega) (by decide))).1
  have hL' : (1-t4SingleRateC*(n:ℝ)^(-t4SingleRateExponent))*t4Nominal n ≤
      t4OriginalPositive n {edge 0 1} :=
    (le_div_iff₀ hp).mp (by linarith)
  calc
    _ = ((n:ℝ)-1)*((1-t4SingleRateC*(n:ℝ)^(-t4SingleRateExponent))*t4Nominal n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL' (by linarith)
end
end JSP960.BookPrivateCavity.SameM
