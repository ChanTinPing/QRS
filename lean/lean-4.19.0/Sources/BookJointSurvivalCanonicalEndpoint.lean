module

public import BookJointSurvivalCanonicalFailure
@[expose] public section

/-! Verified closure request for the real complete-start experiment:
all remaining hypotheses are stated directly on that single process. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly JSP960.CodegreeAsymptotic JSP960.CodegreeDistinctOverlap
open Filter
open scoped Topology
noncomputable section

set_option maxHeartbeats 900000 in
theorem physical_complete_codegree_thresholds_from_tracking_and_single
    {cLow cHigh u : ℝ} (hcLow : 0 < cLow) (hc2 : cLow < 2) (hcHigh : 2 < cHigh)
    (hu : 0 < u) (huThin : u ≤ sharedCutEta)
    (δ dL : ℕ → ℝ) (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ (n:ℝ)^(-u))
    (hTracking : Tendsto (fun n => trackingHit (physicalCompleteOffers n) ∅ (fun _ => False)
      (fun v => ¬canonicalTrackCriterion n u (δ n) v.index v.graph)
      (lowerCommonSteps n) (physicalCompleteTrackingState n)) atTop (𝓝 0))
    (hLowerRate : Tendsto dL atTop (𝓝 0))
    (hSingle : ∀ᶠ n : ℕ in atTop, ∀ b ∈ allSecondBooks (Finset.range n) (tipCount cLow n),
      (1-dL n)*(nominalTerminalEdge n)^(2*tipCount cLow n) ≤
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
        graphBookHit (actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
          (canonicalTrackCriterion n u (δ n))) (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n)) r b)) :
    Tendsto (fun n => actualCodegreeProbability (physicalCompleteOffers n) (physicalCompleteGraph n) n
      (tipCount cLow n)) atTop (𝓝 1) ∧
    Tendsto (fun n => actualCodegreeProbability (physicalCompleteOffers n) (physicalCompleteGraph n) n
      (tipCount cHigh n)) atTop (𝓝 0) := by
  have hBase : ∀ᶠ n : ℕ in atTop, SharedCutBaseData n u (δ n) (physicalCompleteOffers n)
      (physicalCompleteGraph n) (canonicalBaseGuard n u (δ n)) :=
    (eventually_ge_atTop 12).mono fun n hn => canonical_complete_base_data hn u (δ n)
  have hSmall := ((tendsto_rpow_neg_atTop hu).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_lt_const
      (show (0:ℝ)<1 by norm_num)
  have hF : Tendsto (fun n => prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
      !actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
        (canonicalBaseGuard n u (δ n)) r)) atTop (𝓝 0) := by
    apply hTracking.congr'
    filter_upwards [eventually_ge_atTop (12:ℕ),hδ,hSmall] with n hn hd hs
    exact (canonical_base_failure_eq_physical_hit hn u (δ n) (hd.2.trans_lt hs)).symm
  apply actual_codegree_thresholds_from_base hcLow hc2 hcHigh hu huThin δ dL hδ
    physicalCompleteOffers physicalCompleteGraph (fun n => canonicalBaseGuard n u (δ n)) hBase hF hLowerRate
  filter_upwards [hSingle] with n h b hb
  simpa only [graphBookHit,complete_actual_gate_iff_criterion] using h b hb

end
end JSP960.BookJointSurvival.Timeline
