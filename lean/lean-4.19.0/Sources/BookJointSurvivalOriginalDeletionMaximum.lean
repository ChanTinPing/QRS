module

public import BookJointSurvivalPhysicalConditionalSigned
@[expose] public section

/-! Phrase the normalized conclusion directly for uniformly choosing a
currently live triangle and deleting its three edges. The rank
representation has exactly the same terminal query probability. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.RankPermutation JSP960.BookSingleSurvival.HistoryExpectation Filter
open scoped Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem actual_rank_terminal_query_eq_uniform_deletion
    (T : Finset Offer) (g : Graph) (hg : g.Nodup)
    (query : Graph → Bool) (fuel : ℕ) (hFuel : g.length ≤ fuel) :
    prob (actualRankLaw T) (fun r => query (actualRankTerminal T g r)) =
      greedyMean T (fun G => bit (query G)) fuel g := by
  let e := (Fintype.equivFin (OfferType T.toList)).symm
  have h := rankOutcome_mean_eq_greedy e (Finset.nodup_toList T) g hg
    (fun G => bit (query G)) fuel hFuel
  exact h.trans (congrArg (fun S : Finset Offer => greedyMean S (fun G => bit (query G)) fuel g)
    (Finset.toList_toFinset T))

def uniformDeletionMaxErrorProbability (ε : ℝ) (n : ℕ) : ℝ :=
  greedyMean (physicalCompleteOffers n)
    (fun G => bit (decide (ε ≤ |(maximumCodegree (Finset.range n) G:ℝ)/codegreeScale n-2|)))
    (n.choose 2) (physicalCompleteGraph n)

theorem uniformDeletionMaxErrorProbability_eq_rank (ε : ℝ) (n : ℕ) :
    uniformDeletionMaxErrorProbability ε n =
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
        decide (ε ≤ |(maximumCodegree (Finset.range n) (actualRankTerminal (physicalCompleteOffers n)
          (physicalCompleteGraph n) r):ℝ)/codegreeScale n-2|)) := by
  have hLen : (physicalCompleteGraph n).length = n.choose 2 := by
    change (physicalCompleteEdges n).toList.length = n.choose 2
    rw [Finset.length_toList,physicalCompleteEdges_card]
  exact (actual_rank_terminal_query_eq_uniform_deletion (physicalCompleteOffers n)
    (physicalCompleteGraph n) (completeInitial_nodup n)
    (fun G => decide (ε ≤ |(maximumCodegree (Finset.range n) G:ℝ)/codegreeScale n-2|))
    (n.choose 2) hLen.le).symm

theorem uniformDeletion_max_common_neighbours_from_live_rows {a : ℝ}
    (ha : 0 < a) (haThin : a ≤ 2*sharedCutEta)
    (hRows : Tendsto (fun n => trackingHit (physicalCompleteOffers n) ∅
      (fun v => lowerCommonSteps n ≤ v.index)
      (fun v => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) v.index v.graph)
      (lowerCommonSteps n) (physicalCompleteTrackingState n)) atTop (𝓝 0)) :
    ∀ ε > (0:ℝ), Tendsto (uniformDeletionMaxErrorProbability ε) atTop (𝓝 0) := by
  intro ε hε
  exact (physical_normalized_max_codegree_tendsto_two_from_live_rows ha haThin hRows ε hε).congr
    (fun n => (uniformDeletionMaxErrorProbability_eq_rank ε n).symm)

theorem uniformDeletion_max_common_neighbours_from_conditional_signed
    (M : ℕ) (hM : 3 ≤ M) (hMcut : 1/(M:ℝ) ≤ 1/10000000000)
    {γ γ' a η ηD ηS e : ℝ} (hΓ : γ' < γ) (ha : 0 < a) (haγ : a < γ)
    (haM : a+γ < 2/(M:ℝ)) (hη : 0 < η) (hηγ' : η < γ')
    (hηM : η < 1/(12*(M:ℝ))) (hηD : 0 < ηD) (hηD' : ηD < γ') (hηD4 : ηD < 1/4)
    (hηS : 0 < ηS) (hηS' : ηS < γ') (hηSM : ηS < 1/(2*(M:ℝ))) (he : 0 < e)
    (hSigned : ∀ᶠ n : ℕ in atTop,
       physicalBFLConditionalSignedFailure M γ a η ηD ηS e n ≤ (n:ℝ)^(-(1+1:ℝ))) :
    ∀ ε > (0:ℝ), Tendsto (uniformDeletionMaxErrorProbability ε) atTop (𝓝 0) := by
  intro ε hε
  have h := physical_normalized_max_codegree_from_conditional_signed M hM hMcut
    hΓ ha haγ haM hη hηγ' hηM hηD hηD' hηD4 hηS hηS' hηSM he hSigned ε hε
  exact h.congr (fun n => (uniformDeletionMaxErrorProbability_eq_rank ε n).symm)

end
end JSP960.BookJointSurvival.Timeline
