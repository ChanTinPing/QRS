module

public import BookPrivateCavitySameMStaticTrueDegreeGateUniformLimits
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.RankPermutation JSP960.BookSingleSurvival.HistoryExpectation
open JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Classical
noncomputable section

def degreeGateRootReward (e : Edge) (G : Graph) : ℝ := bit (decide (e∈G))

theorem degree_gate_rank_root_mean (A : List Offer) (hA : A.Nodup) (g : Graph) (hg : g.Nodup)
    (e : Edge) :
    degreeGateRankMass A.toFinset g.toFinset e (fun _=>true)=
      degreeCoverValue A.toFinset (degreeGateRootReward e) g := by
  let ι := OfferType A
  let D := rankOutcomeLaw (Fintype.equivFin ι).symm
  let q := degreeGateRootReward e
  have hP : (fun ρ=>bit (degreeGateRankProbe (I:=ι) (n:=Fintype.card ι)
      Subtype.val g.toFinset e (fun _=>true) ρ)) =
      fun ρ=>q (terminalGraph g Subtype.val ρ) := by
    funext ρ
    unfold degreeGateRankProbe terminalGraph q degreeGateRootReward
    rw [degree_gate_set_scan_correct _ _ g hg]
    simp only [List.filter_true, Function.comp_def,List.mem_toFinset]
    apply congrArg bit
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; rfl)
  change mean D (fun ρ=>bit (degreeGateRankProbe Subtype.val g.toFinset e (fun _=>true) ρ)) =
    greedyMean A.toFinset q g.length g
  rw [hP]
  exact rankOutcome_mean_eq_greedy _ hA g hg q g.length le_rfl

theorem degree_gate_finite_pruned_greedy (s : DegreeGateCoverChart) (T : Finset Offer)
    (e : Edge) (S : Finset Offer) (j : ℕ) :
    degreeGateFiniteRootPruned s T e (fun _=>true) S j =
      degreeGateCoverPay (degreeGateLayers T s j).roster (degreeGateRootReward e)
        (degreeGateLayers T s j).graph S := by
  let c := degreeGateLayers T s j
  let g := degreeGateFiltered c.graph S
  have hg : g.Nodup := c.nodup.filter _
  have h := degree_gate_rank_root_mean c.roster.toList (nodup_toList _) g hg e
  simpa only [toList_toFinset] using h

theorem degree_gate_cover_all_offers_live (s : DegreeGateCoverChart) :
    liveProposals s.roster s.graph=s.roster := by
  ext t
  simp only [liveProposals,mem_filter]
  exact ⟨fun ht=>ht.1,fun ht=>⟨ht,s.live t ht⟩⟩

theorem degree_gate_finite_sync_first_cancel (s : DegreeGateCoverChart) (T : Finset Offer)
    (hs : degreeGateTyped s T) (e : Edge) (j : ℕ) :
    (∑ t∈T,degreeGateSyncSlope s T e (fun _=>true) t j 0)=0 := by
  let c := degreeGateLayers T s j
  have h := degree_gate_cover_sum_cancel c.roster c.graph c.nodup
    (degreeGateRootReward e) c.physical T (by
      rw [degree_gate_cover_all_offers_live]; exact degree_gate_layers_typed s T hs j)
  unfold degreeGateGroup at h
  rw [degree_gate_cover_all_offers_live] at h
  calc
    _ = ∑ t∈T,(({o ∈ c.roster | c.physical o=t}).toList.map fun o=>
        degreeGateCoverPay c.roster (degreeGateRootReward e) c.graph {o}-
          degreeGateCoverPay c.roster (degreeGateRootReward e) c.graph ∅).sum := by
      apply sum_congr rfl
      intro t ht
      unfold degreeGateSyncSlope
      rw [degree_gate_slope_zero]
      simp only [degree_gate_finite_pruned_greedy]
      rfl
    _ = 0 := h
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
