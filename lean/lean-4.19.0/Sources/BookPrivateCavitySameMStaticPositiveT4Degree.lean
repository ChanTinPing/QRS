module

public import BookPrivateCavitySameMStaticPositiveT4Single
public import CriticalQueryTrueResidualForestSpectralDeletion
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.CriticalQuery.FixedSample JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalInvariants JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookSingleSurvival.HistoryExpectation
open scoped Topology
noncomputable section

theorem t4_rank_mean_degree_eq_marginal (n : ℕ) (hn : 2≤n) :
    mean (t4RankN n) (fun r=>removalDegreeReward n
      (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r)) =
      ((n:ℝ)-1)*t4OriginalPositive n {edge 0 1} := by
  classical
  let D := t4RankN n
  let A := fun r => actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r
  let μ := t4OriginalPositive n {edge 0 1}
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hAdj (r : ActualRank (physicalCompleteOffers n)) (x y : Fin n) :
      forestAdjMatrix (removalSimpleGraph n (A r)) x y =
        if x=y then 0 else bit (t4SeedHit {edge x.val y.val} (A r)) := by
    have he : canonicalEdge x.val y.val=edge x.val y.val := rfl
    by_cases h : x=y
    · simp [h,forestAdjMatrix]
    · simp only [forestAdjMatrix,removalSimpleGraph,true_and,ite_false,not_false_eq_true,
        bit,t4SeedHit_spec,singleton_subset_iff,List.mem_toFinset,he, ne_eq,h,true_and]
  have hInner (x y : Fin n) :
      ∑ r∈D.outcomes,D.weight r*forestAdjMatrix (removalSimpleGraph n (A r)) x y = if x=y then 0 else μ := by
    by_cases h : x=y
    · simp [hAdj,h]
    · simp only [hAdj,h,ite_false]
      change t4OriginalPositive n {edge x.val y.val}=μ
      exact t4_singleton_mass_constant n _ _ _ _ x.isLt y.isLt (by omega) (by omega)
        (fun hh=>h (Fin.ext hh)) (by decide)
  change mean D (fun r=>removalDegreeReward n (A r))=_
  simp only [mean,removalDegreeReward,forestActualMeanDegree,forestUniformMean,
    card_univ,Fintype.card_fin,forestHostDegree,div_eq_mul_inv,←mul_assoc,←sum_mul,mul_sum]
  rw [sum_comm]
  have hSum :
      (∑ x : Fin n,∑ r∈D.outcomes,∑ y : Fin n,D.weight r*
        forestAdjMatrix (removalSimpleGraph n (A r)) x y)=
      ∑ x : Fin n,∑ y : Fin n,if x=y then 0 else μ := by
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    exact sum_congr rfl (fun y _=>hInner x y)
  rw [hSum]
  have he (x : Fin n) : (∑ y : Fin n,if x=y then 0 else μ)=((n:ℝ)-1)*μ := by
    have hA : (∑ y : Fin n,if x=y then 0 else μ)=
        ∑ y∈(univ : Finset (Fin n)).erase x,μ := by
      have hI (y : Fin n) : (if x=y then 0 else μ)=(if y≠x then μ else 0) := by
        by_cases h : x=y
        · simp [h]
        · simp [h,Ne.symm h]
      simp only [hI,←sum_filter]
      congr 1
      ext y
      simp
    rw [hA,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin]
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  simp only [he,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  change _ = ((n:ℝ)-1)*μ
  field_simp
theorem t4_greedy_mean_degree_lower (u : ℝ) (hu : 0<u) :
    ∀ᶠ n : ℕ in atTop,
      ((n:ℝ)-1)*t4Nominal n*(1-u) ≤
        greedyMean (physicalCompleteOffers n) (removalDegreeReward n)
          (physicalCompleteGraph n).length (physicalCompleteGraph n) := by
  filter_upwards [t4_original_single_positive u hu,eventually_ge_atTop (2:ℕ)] with n hn hn2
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
  have hL := (abs_lt.mp (hn 0 1 (by omega) (by omega) (by decide))).1
  have hL' : (1-u)*t4Nominal n ≤ t4OriginalPositive n {edge 0 1} :=
    ((lt_div_iff₀ hp).mp (by linarith)).le
  calc
    _ = ((n:ℝ)-1)*((1-u)*t4Nominal n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL' (by linarith)
end
end JSP960.BookPrivateCavity.SameM
