module

public import BookJointSurvivalCanonicalAggregateGuard
@[expose] public section

/-! Both maximum-codegree thresholds on the complete-start rank law
require only the stopped live-codegree corridor. One-book survival is
not assumed: the true aggregate first moment was assembled above. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly JSP960.CodegreeAsymptotic JSP960.CodegreeDistinctOverlap
open JSP960.BookSingleSurvival.AggregateAsymptotic Filter
open scoped Topology BigOperators
noncomputable section

theorem canonical_row_delta_eventual {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ (n:ℝ)^(-a) ∧ (n:ℝ)^(-a) ≤ (n:ℝ)^(-(a/4)) := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity,Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)⟩

theorem canonical_pool_error_eventual {a : ℝ} (ha : 0 < a) (haThin : a ≤ 2*sharedCutEta) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ canonicalLowerPoolError n a ∧
      canonicalLowerPoolError n a ≤ (n:ℝ)^(-(a/128)) := by
  have h1 := eventual_const_rpow_absorption (c:=2) (a:=(-(a/64))) (b:=(-(a/128))) (by linarith)
  have h2 := eventual_const_rpow_absorption (c:=4) (a:=(-1)) (b:=(-(a/128)))
    (by have h := sharedCutEta_lower_admissible.2; linarith)
  filter_upwards [h1,h2,eventually_ge_atTop (1:ℕ)] with n h1n h2n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold canonicalLowerPoolError
  rw [Real.rpow_neg_one] at h2n
  exact ⟨by positivity,by linarith only [h1n,h2n,show 2/(n:ℝ)=2*(n:ℝ)⁻¹ by rw [div_eq_mul_inv]]⟩

set_option maxHeartbeats 1050000 in
theorem canonical_aggregate_failure_vanishes {a : ℝ} (ha : 0 < a) (haThin : a ≤ 2*sharedCutEta)
    (hRows : Tendsto (fun n => trackingHit (physicalCompleteOffers n) ∅
      (fun v => lowerCommonSteps n ≤ v.index)
      (fun v => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) v.index v.graph)
      (lowerCommonSteps n) (physicalCompleteTrackingState n)) atTop (𝓝 0)) :
    Tendsto (fun n => prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
      !actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
        (canonicalAggregateGuard n a) r)) atTop (𝓝 0) := by
  let u := a/4
  let δ (n : ℕ) := (n:ℝ)^(-a)
  let T := physicalCompleteOffers
  let g := physicalCompleteGraph
  let H := lowerCommonSteps
  let base (n : ℕ) := canonicalBaseGuard n u (δ n)
  let strong (n : ℕ) := sharedEnhancedGuard n (base n)
  let live (n : ℕ) := canonicalLiveRowGuard n (δ n)
  let bad (n : ℕ) := canonicalAllPairBad n (a/64)
  have hu : 0 < u := by unfold u; positivity
  have hBase : ∀ᶠ n : ℕ in atTop, SharedCutBaseData n u (δ n) (T n) (g n) (base n) :=
    (eventually_ge_atTop 12).mono fun n hn => canonical_complete_base_data hn u (δ n)
  have hW := eventually_canonical_wheel_gate_from_live_rows ha haThin
  have hI := eventually_shared_induced_gate_relative (show (0:ℝ)<1 by norm_num) hu δ
    (canonical_row_delta_eventual ha) T g base hBase
  have hP := eventually_canonical_allPair_loss ha haThin
  have hInv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hAll := ((hRows.add hInv).add hInv).add (hInv.const_mul 2)
  simp only [add_zero,mul_zero] at hAll
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAll
  · exact Eventually.of_forall fun n => by
      unfold prob
      exact Finset.sum_nonneg (fun r hr => mul_nonneg ((actualRankLaw (T n)).weight_nonneg r hr)
        (by unfold bit; split <;> norm_num))
  · filter_upwards [hW,hI,hP] with n hw hi hp
    have h := actual_guard_missing_refine_by_live (T n) (H n) (g n) (live n) (strong n) (bad n)
      (fun i G h => canonical_base_implies_live n a i G h.1)
    refine h.trans (add_le_add ?_ ?_)
    · have h₁ := sharedEnhancedGuard_missing_probability (T n) (H n) (g n) (base n) (sharedInducedBad n)
      have hi' := hi 0 (Nat.zero_le _)
      rw [pow_zero,mul_one] at hi'
      exact h₁.trans (add_le_add (hw _ le_rfl) hi')
    · have hh := actual_rank_lost_guard_le_tracking (T n) (H n) (g n) (completeInitial_nodup n)
        (live n) (bad n) (fun _ => 0) (fun _ => 0)
      exact (hh.trans hp).trans_eq (by rw [div_eq_mul_inv])

set_option maxHeartbeats 1450000 in
theorem physical_complete_maximum_codegree_from_live_rows
    {cLow cHigh a : ℝ} (hcLow : 0 < cLow) (hc2 : cLow < 2) (hcHigh : 2 < cHigh)
    (ha : 0 < a) (haThin : a ≤ 2*sharedCutEta)
    (hRows : Tendsto (fun n => trackingHit (physicalCompleteOffers n) ∅
      (fun v => lowerCommonSteps n ≤ v.index)
      (fun v => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) v.index v.graph)
      (lowerCommonSteps n) (physicalCompleteTrackingState n)) atTop (𝓝 0)) :
    Tendsto (fun n => actualCodegreeProbability (physicalCompleteOffers n) (physicalCompleteGraph n) n
      (tipCount cLow n)) atTop (𝓝 1) ∧
    Tendsto (fun n => actualCodegreeProbability (physicalCompleteOffers n) (physicalCompleteGraph n) n
      (tipCount cHigh n)) atTop (𝓝 0) := by
  refine ⟨?_,physical_complete_codegree_upper_from_live_rows hcHigh ha haThin hRows⟩
  let u := a/4
  let b := a/128
  let δ (n : ℕ) := (n:ℝ)^(-a)
  let T := physicalCompleteOffers
  let g := physicalCompleteGraph
  let H := lowerCommonSteps
  let base (n : ℕ) := canonicalBaseGuard n u (δ n)
  let good (n : ℕ) := canonicalAggregateGuard n a
  let thin (n : ℕ) := sharedEnhancedGuard n (base n)
  let I (n : ℕ) := actualRankLaw (T n)
  let U (n : ℕ) := Finset.range n
  let p := nominalTerminalEdge
  let gate (n : ℕ) := actualRankGate (T n) (H n) (g n) (good n)
  let B (n : ℕ) := actualTerminalBook (T n) (g n)
  have hu : 0 < u := by unfold u; positivity
  have hb : 0 < b := by unfold b; positivity
  have huThin : u ≤ sharedCutEta := by unfold u; linarith [sharedCutEta_lower_admissible.1]
  have hbU : b ≤ u/8 := by unfold b u; linarith
  have hδ := canonical_row_delta_eventual ha
  have hBase : ∀ᶠ n : ℕ in atTop, SharedCutBaseData n u (δ n) (T n) (g n) (base n) :=
    (eventually_ge_atTop 12).mono fun n hn => canonical_complete_base_data hn u (δ n)
  have hPool := (eventually_ge_atTop (12:ℕ)).mono fun n hn G (h : good n (H n) G) =>
    canonical_terminal_pool_corridor hn a G h.2
  obtain ⟨err,hErr,hFirst⟩ := actual_aggregate_first_from_enhanced_pool hcLow hu huThin hb hbU δ
    (fun n => canonicalLowerPoolError n a) hδ (canonical_pool_error_eventual ha haThin) base good hBase
    (fun n i G h => h.1) hPool (canonical_aggregate_failure_vanishes ha haThin hRows)
  have hPure := shared_cut_pure_tracker_margins hcLow hu huThin δ hδ
  have hG : ∀ᶠ n : ℕ in atTop, CommonCutGraphData n sharedWheelOrder
      (bookSupportCap (sharedUpperRoots cLow n) 4 (sharedUpperDepth n)) (lowerCommonSteps n)
      u (lowerCommonD n) (δ n) (lowerCommonM₀ n) (lowerCommonEll n) (T n) (g n) (thin n) := by
    filter_upwards [hBase,hPure] with n hb hp
    exact shared_enhanced_guard_graph_data cLow u (δ n) (T n) (g n) (base n) hb hp.hMass
  have hE (e : ℝ) (he : 0 < e) :
      ∀ᶠ n in atTop, RelativeBookSurvival (I n) (U n) (tipCount cLow n)
        (gateHit (gate n) (B n)) (p n) 1 e (1+e) := by
    have hUp := shared_integer_cut_original_rank_upper hcLow hu huThin δ hδ T g thin hG he
    filter_upwards [hUp] with n hUpper
    apply sparse_book_count_from_common_rank (T n) (H n) (g n) (good n) (U n) (tipCount cLow n) (p n) 1 e
    · intro b hb
      simp only [sub_self,zero_mul]
      unfold prob
      exact Finset.sum_nonneg (fun r hr => mul_nonneg ((I n).weight_nonneg r hr)
        (by unfold bit; split <;> norm_num))
    · intro F hSize hSp
      refine (prob_mono_on (I n) _ (seedHit (actualRankGate (T n) (H n) (g n) (thin n))
        (actualRankTerminal (T n) (g n)) F) ?_).trans (hUpper F hSize hSp)
      intro w _ hw
      simp only [seedHit,Bool.and_eq_true,decide_eq_true_eq] at hw ⊢
      refine ⟨?_,hw.2⟩
      have hh := hw.1
      simp only [actualRankGate,decide_eq_true_eq] at hh ⊢
      exact traceGood_pointwise_mono (fun _ _ h => h.1) _ _ _ _ hh
  obtain ⟨e,hE0,hEt,hEs⟩ := eventually_diagonal_positive_error _ hE
  have hM : Tendsto (fun n : ℕ => Real.log (1+e n)/Real.log (n:ℝ)) atTop (𝓝 0) := by
    have hA : Tendsto (fun n => 1+e n) atTop (𝓝 1) := by simpa only [add_zero] using hEt.const_add 1
    have h0 := (Real.continuousAt_log (show (1:ℝ)≠0 by norm_num)).tendsto.comp hA
    simp only [Real.log_one,Function.comp_def] at h0
    have h1 := tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop))
    simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using h0.mul h1
  have hL := lower_threshold_of_aggregate_first hcLow hc2 (show (0:ℝ)<1/2 by norm_num)
    (show (1:ℝ) ≤ 2 by norm_num) I U Finset.card_range (fun n => gateHit (gate n) (B n)) p err e
    (fun n => 1+e n) nominal_terminal_calibration (Eventually.of_forall fun n => (hE0 n).le)
    (Eventually.of_forall fun n => add_pos (by norm_num) (hE0 n)) hErr hEt hM
    (by
      unfold graphBookHit at hFirst
      dsimp only [p,I,gate,B,T,H,g]
      unfold gateHit actualTerminalBook
      simpa only [U,Finset.card_range] using hFirst) hEs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
  · exact Eventually.of_forall fun n => gated_hitProb_le (I n) _ (gate n) (B n)
  · exact Eventually.of_forall fun n => (hitProb_mem_Icc (I n) _ (B n)).2

end
end JSP960.BookJointSurvival.Timeline
