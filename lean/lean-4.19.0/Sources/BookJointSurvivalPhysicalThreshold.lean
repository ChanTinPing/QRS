module

public import BookJointSurvivalCanonicalWheelGate
@[expose] public section

/-! Complete-start entry point with the wheel concentration already
paid. Only the live codegree stopped estimate and relative single-book
lower remain stochastic inputs. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly JSP960.CodegreeAsymptotic JSP960.CodegreeDistinctOverlap Filter
open scoped Topology
noncomputable section

set_option maxHeartbeats 800000 in
theorem physical_complete_codegree_thresholds_from_live_rows_and_single
    {cLow cHigh a : ℝ} (hcLow : 0 < cLow) (hc2 : cLow < 2) (hcHigh : 2 < cHigh)
    (ha : 0 < a) (haThin : a ≤ 2*sharedCutEta)
    (dL : ℕ → ℝ) (hLowerRate : Tendsto dL atTop (𝓝 0))
    (hRows : Tendsto (fun n => trackingHit (physicalCompleteOffers n) ∅
      (fun v => lowerCommonSteps n ≤ v.index)
      (fun v => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) v.index v.graph)
      (lowerCommonSteps n) (physicalCompleteTrackingState n)) atTop (𝓝 0))
    (hSingle : ∀ᶠ n : ℕ in atTop, ∀ b ∈ allSecondBooks (Finset.range n) (tipCount cLow n),
      (1-dL n)*(nominalTerminalEdge n)^(2*tipCount cLow n) ≤
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
        graphBookHit (actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
          (canonicalTrackCriterion n (a/4) ((n:ℝ)^(-a))))
          (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n)) r b)) :
    Tendsto (fun n => actualCodegreeProbability (physicalCompleteOffers n) (physicalCompleteGraph n) n
      (tipCount cLow n)) atTop (𝓝 1) ∧
    Tendsto (fun n => actualCodegreeProbability (physicalCompleteOffers n) (physicalCompleteGraph n) n
      (tipCount cHigh n)) atTop (𝓝 0) := by
  let u := a/4
  let δ (n : ℕ) := (n:ℝ)^(-a)
  have hu : 0 < u := by unfold u; positivity
  have huThin : u ≤ sharedCutEta := by
    have := sharedCutEta_lower_admissible.1
    unfold u
    linarith
  have hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ (n:ℝ)^(-u) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨by unfold δ; positivity,Real.rpow_le_rpow_of_exponent_le hn1 (by unfold u; linarith)⟩
  have hBase : ∀ᶠ n : ℕ in atTop, SharedCutBaseData n u (δ n) (physicalCompleteOffers n)
      (physicalCompleteGraph n) (canonicalBaseGuard n u (δ n)) :=
    (eventually_ge_atTop 12).mono fun n hn => canonical_complete_base_data hn u (δ n)
  have hInv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hW := eventually_canonical_wheel_gate_from_live_rows ha haThin
  have hF : Tendsto (fun n => prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
      !actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
        (canonicalBaseGuard n u (δ n)) r)) atTop (𝓝 0) := by
    have h := hRows.add hInv
    rw [add_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · exact Eventually.of_forall fun n => by
        unfold prob
        apply Finset.sum_nonneg
        intro r hr
        apply mul_nonneg ((actualRankLaw _).weight_nonneg r hr)
        cases hR : actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n)
          (physicalCompleteGraph n) (canonicalBaseGuard n u (δ n)) r <;> simp [bit,hR]
    · exact hW.mono fun n hn => hn _ le_rfl
  apply actual_codegree_thresholds_from_base hcLow hc2 hcHigh hu huThin δ dL hδ physicalCompleteOffers
    physicalCompleteGraph (fun n => canonicalBaseGuard n u (δ n)) hBase hF hLowerRate
  filter_upwards [hSingle] with n h b hb
  simpa only [graphBookHit,complete_actual_gate_iff_criterion] using h b hb

end
end JSP960.BookJointSurvival.Timeline
