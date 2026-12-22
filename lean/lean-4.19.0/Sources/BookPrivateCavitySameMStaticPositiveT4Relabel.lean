module

public import BookSingleSurvivalHistoryExpectation
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.HistoryExpectation
noncomputable section

theorem t4_greedy_mean_relabel (T U : Finset Offer) (e : Offer ↪ Offer)
    (R : Graph→Graph→Prop) (q s : Graph→ℝ)
    (hReward : ∀ g h,R g h → q g=s h)
    (hLive : ∀ g h,R g h → (liveProposals T g).map e=liveProposals U h)
    (hStep : ∀ g h,R g h → ∀ t∈liveProposals T g,
      R (removeOffer g t) (removeOffer h (e t))) :
    ∀ fuel g h,R g h→greedyMean T q fuel g=greedyMean U s fuel h := by
  classical
  intro fuel
  induction fuel with
  | zero => exact hReward
  | succ k ih =>
    intro g h hr
    have hL := hLive g h hr
    have hN : (liveProposals T g).Nonempty ↔ (liveProposals U h).Nonempty := by rw [←hL]; simp
    have hC : (liveProposals T g).card = (liveProposals U h).card := by rw [←hL,Finset.card_map]
    by_cases he : (liveProposals T g).Nonempty
    · rw [greedyMean,greedyMean,ite_eq_left he,ite_eq_left (hN.mp he),←hC]
      congr 1
      rw [←hL,Finset.sum_map]
      exact Finset.sum_congr rfl (fun t ht => ih _ _ (hStep g h hr t ht))
    · rw [greedyMean,greedyMean,ite_eq_right he,ite_eq_right (fun hh=>he (hN.mpr hh))]
      exact hReward _ _ hr
end
end JSP960.BookPrivateCavity.SameM
