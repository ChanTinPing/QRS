module

public import CriticalQueryTrueResidualForestNativeSixTrace
public import CriticalQueryPhysicalHostCodegree
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical Topology
noncomputable section

theorem forest_native_adj_iff_deletion (g : Graph) (hg : Canonical g) (x y : ℕ) :
    (forestNativeGraph g).Adj x y ↔ (deletionHost g).Adj x y := by
  change (x≠y ∧ edge x y∈g)↔x≠y ∧ adjacent g x y
  constructor
  · rintro ⟨hne,he⟩
    refine ⟨hne,?_⟩
    rcases le_total x y with h|h
    · exact Or.inl (by rwa [edge_of_le h] at he)
    · exact Or.inr (by rwa [edge_comm,edge_of_le h] at he)
  · rintro ⟨hne,h|h⟩
    · exact ⟨hne,by rw [edge_of_le (hg _ h).le]; exact h⟩
    · exact ⟨hne,by rw [edge_comm,edge_of_le (hg _ h).le]; exact h⟩

theorem forest_terminal_adjacency_fin_nat (n : ℕ) (r : OriginalRank n) (x y : Fin n) :
    forestAdjMatrix (terminalSampleHost n r) x y =
      forestAdjMatrix (forestNativeGraph (actualRankTerminal (physicalCompleteOffers n)
        (physicalCompleteGraph n) r)) x.val y.val := by
  let g := actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r
  unfold forestAdjMatrix
  by_cases h : (terminalSampleHost n r).Adj x y
  · have hn := (forest_native_adj_iff_deletion g (physical_terminal_sampleHost_canonical n r) x.val y.val).mpr h
    rw [ite_eq_left h,ite_eq_left hn]
  · have hn : ¬(forestNativeGraph g).Adj x.val y.val := fun hn=>h
      ((forest_native_adj_iff_deletion g (physical_terminal_sampleHost_canonical n r) x.val y.val).mp hn)
    rw [ite_eq_right h,ite_eq_right hn]

theorem forest_terminal_sample_host_six (n : ℕ) (r : OriginalRank n) :
    forestClosedSixMass (univ:Finset (Fin n)) (forestAdjMatrix (terminalSampleHost n r))=
      forestClosedSixMass (range n) (forestAdjMatrix (forestNativeGraph
        (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r))) := by
  simp only [forest_closed_six_explicit,forest_terminal_adjacency_fin_nat]
  simp_rw [←Fin.sum_univ_eq_sum_range]

theorem forest_terminal_sample_host_native_degree (n : ℕ) (r : OriginalRank n) (x : Fin n) :
    forestHostDegree (univ:Finset (Fin n)) (forestAdjMatrix (terminalSampleHost n r)) x=
      forestHostDegree (range n) (forestAdjMatrix (forestNativeGraph
        (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r))) x.val := by
  unfold forestHostDegree
  simp_rw [forest_terminal_adjacency_fin_nat,←Fin.sum_univ_eq_sum_range]

theorem forest_terminal_sample_host_six_mean (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop,
      let D := actualRankLaw (physicalCompleteOffers n)
      forestExpect D.outcomes D.weight (fun r=>
        forestClosedSixMass (univ:Finset (Fin n)) (forestAdjMatrix (terminalSampleHost n r)))≤
          ((n:ℝ)*t4Nominal n)^6*(1+τ) := by
  filter_upwards [forest_native_six_trace_upper_relative τ hτ] with n hn
  dsimp only
  simp_rw [forest_terminal_sample_host_six]
  exact hn

end
end JSP960.CriticalQuery.FixedSample

