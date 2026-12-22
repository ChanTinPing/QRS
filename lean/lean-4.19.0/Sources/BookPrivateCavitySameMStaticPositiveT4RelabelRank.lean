module

public import BookPrivateCavitySameMStaticPositiveT4RelabelGraph
public import BookPrivateCavitySameMStaticPositiveT4Finish
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.HistoryExpectation JSP960.BookSingleSurvival.RankPermutation
open Finset JSP960.BookJointSurvival.Timeline
noncomputable section

theorem t4_complete_edge_iff (n x y : ℕ) :
    edge x y∈physicalCompleteGraph n ↔ x<n ∧ y<n ∧ x≠y := by
  rw [physicalCompleteGraph,Finset.mem_toList,mem_physicalCompleteEdges]
  rcases le_total x y with h|h
  · rw [edge_of_le h]
    simp only
    omega
  · rw [edge_comm x y,edge_of_le h]
    simp only
    omega

theorem t4_complete_relabel (n : ℕ) (σ : Equiv.Perm ℕ)
    (hσ : ∀ x,x<n ↔ σ x<n) :
    t4GraphsRelabel σ (physicalCompleteGraph n) (physicalCompleteGraph n) := by
  refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
  intro x y
  rw [t4_complete_edge_iff,t4_complete_edge_iff,←hσ,←hσ]
  simp

theorem t4_rank_reward_relabel (n : ℕ) (σ : Equiv.Perm ℕ) (hσ : ∀ x,x<n ↔ σ x<n)
    (q s : Graph→ℝ) (h : ∀ g h,t4GraphsRelabel σ g h→q g=s h) :
    let T := physicalCompleteOffers n
    let g := physicalCompleteGraph n
    JSP960.BookSingleSurvival.PrefixMixture.mean (actualRankLaw T) (fun r=>q (actualRankTerminal T g r)) =
      JSP960.BookSingleSurvival.PrefixMixture.mean (actualRankLaw T) (fun r=>s (actualRankTerminal T g r)) := by
  classical
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  have hN : g.Nodup := Finset.nodup_toList _
  have he (w : Graph→ℝ) :
      JSP960.BookSingleSurvival.PrefixMixture.mean (actualRankLaw T) (fun r=>w (actualRankTerminal T g r)) =
        greedyMean T w g.length g := by
    simpa only [Finset.toList_toFinset] using!
      rankOutcome_mean_eq_greedy (Fintype.equivFin (JSP960.BookSingleSurvival.Catalog.OfferType T.toList)).symm
        (Finset.nodup_toList T) g hN w g.length le_rfl
  exact (he q).trans ((t4_greedy_relabel_physical n σ hσ q s h g.length g g
    (t4_complete_relabel n σ hσ)).trans (he s).symm)

theorem t4_original_single_relabel (n : ℕ) (σ : Equiv.Perm ℕ) (hσ : ∀ x,x<n ↔ σ x<n) (x y : ℕ) :
    t4OriginalPositive n {edge x y} = t4OriginalPositive n {edge (σ x) (σ y)} := by
  let q : Edge→Graph→ℝ := fun e g => bit (t4SeedHit {e} g)
  apply t4_rank_reward_relabel n σ hσ (q (edge x y)) (q (edge (σ x) (σ y)))
  intro g h hh
  unfold q
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [t4SeedHit_spec,t4SeedHit_spec,Finset.singleton_subset_iff,Finset.singleton_subset_iff,
    List.mem_toFinset,List.mem_toFinset]
  exact hh.2.2 x y
end
end JSP960.BookPrivateCavity.SameM
