module

public import BookJointSurvivalPhysicalThreshold
@[expose] public section

/-! The upper threshold does not depend on any one-book lower. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly JSP960.CodegreeAsymptotic JSP960.CodegreeDistinctOverlap Filter
open scoped Topology
noncomputable section

set_option maxHeartbeats 950000 in
theorem physical_complete_codegree_upper_from_live_rows
    {c a : ℝ} (hc : 2 < c) (ha : 0 < a) (haThin : a ≤ 2*sharedCutEta)
    (hRows : Tendsto (fun n => trackingHit (physicalCompleteOffers n) ∅
      (fun v => lowerCommonSteps n ≤ v.index)
      (fun v => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) v.index v.graph)
      (lowerCommonSteps n) (physicalCompleteTrackingState n)) atTop (𝓝 0)) :
    Tendsto (fun n => actualCodegreeProbability (physicalCompleteOffers n) (physicalCompleteGraph n) n
      (tipCount c n)) atTop (𝓝 0) := by
  let u := a/4
  let δ (n : ℕ) := (n:ℝ)^(-a)
  let T := physicalCompleteOffers
  let g := physicalCompleteGraph
  let base (n : ℕ) := canonicalBaseGuard n u (δ n)
  let G (n : ℕ) := actualRankGate (T n) (lowerCommonSteps n) (g n)
    (sharedEnhancedGuard n (base n))
  let H (n : ℕ) := actualRankLaw (T n)
  let hit (n : ℕ) := actualTerminalBook (T n) (g n)
  let p := nominalTerminalEdge
  have hc0 : 0 < c := by linarith
  have hu : 0 < u := by unfold u; positivity
  have hThin : u ≤ sharedCutEta := by unfold u; linarith [sharedCutEta_lower_admissible.1]
  have hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ (n:ℝ)^(-u) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨by unfold δ; positivity,Real.rpow_le_rpow_of_exponent_le hn1 (by unfold u; linarith)⟩
  have hBase : ∀ᶠ n : ℕ in atTop, SharedCutBaseData n u (δ n) (T n) (g n) (base n) :=
    (eventually_ge_atTop 12).mono fun n hn => canonical_complete_base_data hn u (δ n)
  have hPure := shared_cut_pure_tracker_margins hc0 hu hThin δ hδ
  have hG : ∀ᶠ n : ℕ in atTop, CommonCutGraphData n sharedWheelOrder
      (bookSupportCap (sharedUpperRoots c n) 4 (sharedUpperDepth n)) (lowerCommonSteps n)
      u (lowerCommonD n) (δ n) (lowerCommonM₀ n) (lowerCommonEll n) (T n) (g n)
        (sharedEnhancedGuard n (base n)) := by
    filter_upwards [hBase,hPure] with n hb hp
    exact shared_enhanced_guard_graph_data c u (δ n) (T n) (g n) (base n) hb hp.hMass
  have hU := shared_integer_cut_original_rank_upper hc0 hu hThin δ hδ T g
    (fun n => sharedEnhancedGuard n (base n)) hG (show (0:ℝ)<1 by norm_num)
  have hW := eventually_canonical_wheel_gate_from_live_rows ha haThin
  have hCost := eventually_shared_induced_gate_relative hc0 hu δ hδ T g base hBase
  have hInv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hMissBound : ∀ᶠ n in atTop, prob (H n) (fun rank => !G n rank) ≤
      trackingHit (physicalCompleteOffers n) ∅ (fun v => lowerCommonSteps n ≤ v.index)
        (fun v => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) v.index v.graph)
        (lowerCommonSteps n) (physicalCompleteTrackingState n) + (n:ℝ)⁻¹ + (n:ℝ)⁻¹ := by
    filter_upwards [hW,hCost] with n hw hs
    have h := sharedEnhancedGuard_missing_probability (T n) (lowerCommonSteps n) (g n)
      (base n) (sharedInducedBad n)
    have hx := hs 0 (Nat.zero_le _)
    rw [pow_zero,mul_one] at hx
    exact h.trans (add_le_add (hw _ le_rfl) hx)
  have hMu : Tendsto (exactBookMass (1/2:ℝ) (tipCount c)) atTop (𝓝 0) := by
    have hh := (exactBookMass_relative hc0 (show (0:ℝ)<1/2 by norm_num)).mul
      (bookMass_tendsto_zero hc (show (0:ℝ)<1/2 by norm_num))
    rw [one_mul] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hf : (0:ℝ) < (tipCount c n).factorial := by exact_mod_cast Nat.factorial_pos _
    have hm : 0 < bookMass (1/2:ℝ) (tipCount c) n := by unfold bookMass; positivity
    exact div_mul_cancel₀ _ hm.ne'
  have h := ((hRows.add hInv).add hInv).add (hMu.const_mul (1+(1:ℝ)))
  simp only [add_zero,mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun n => (hitProb_mem_Icc (H n) _ (hit n)).1
  · filter_upwards [hU,hMissBound,nominal_terminal_calibration] with n hUpper hMiss hCal
    let U := Finset.range n
    let k := tipCount c n
    have hOne (b : Book ℕ) (hb : b ∈ allSecondBooks U k) :
        prob (H n) (fun w => gateHit (G n) (hit n) w b) ≤ (1+1)*(p n)^(2*k) := by
      change prob (H n) (fun w => G n w && actualTerminalBook (T n) (g n) w b) ≤ _
      rw [actualBook_and_gate_is_seed]
      have hC := book_spokes_card hb
      rw [←hC]
      exact hUpper _ (hC ▸ by unfold k; omega) (fun A =>
        (within_spokes_card_le A _ _ (mem_books.mp hb).1.2.le).trans (by omega))
    have hFold := first_mass_upper (H n) U k (gateHit (G n) (hit n)) hOne
    have hEq : mass n k (p n) = exactBookMass (1/2:ℝ) (tipCount c) n := by
      rw [mass,exactBookMass,pow_mul _ 2,hCal.2.1]
    rw [show U.card = n from Finset.card_range n,hEq] at hFold
    exact (hitProb_le_gated_plus_bad (H n) (allSecondBooks U k) (G n) (hit n)).trans
      (add_le_add hMiss ((hitProb_le_first (H n) (allSecondBooks U k) (gateHit (G n) (hit n))).trans hFold))

end
end JSP960.BookJointSurvival.Timeline
