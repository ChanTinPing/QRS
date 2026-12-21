module

public import BookJointSurvivalDiagonalError
@[expose] public section

/-! The true terminal codegree thresholds, conditional only on base
corridor/wheels and the base single-book lower. The induction, rare
spread strengthening and all two-book upper inputs are internal. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly JSP960.CodegreeAsymptotic JSP960.CodegreeDistinctOverlap Filter
open scoped Topology
noncomputable section

def nominalTerminalEdge (n : ℕ) : ℝ := (Real.sqrt (2*(n:ℝ)))⁻¹

theorem nominal_terminal_calibration :
    ∀ᶠ n : ℕ in atTop, 0 < nominalTerminalEdge n ∧
      (nominalTerminalEdge n)^2 = (1/2:ℝ)/n ∧
      (nominalTerminalEdge n)⁻¹ ≤ 2*Real.sqrt n := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨by unfold nominalTerminalEdge; positivity,?_,?_⟩
  · unfold nominalTerminalEdge
    rw [inv_pow,Real.sq_sqrt (by positivity),div_eq_mul_inv,mul_inv]
    norm_num
  · unfold nominalTerminalEdge
    rw [inv_inv, Real.sqrt_mul (by norm_num)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have hn := Real.sqrt_nonneg 2
    nlinarith

def actualTerminalBook (T : Finset Offer) (g : Graph) (rank : ActualRank T) (b : Book ℕ) : Bool :=
  bookPresent (fun x y => edge x y ∈ actualRankTerminal T g rank) b

def actualCodegreeProbability (T : Finset Offer) (g : Graph) (n k : ℕ) : ℝ :=
  hitProb (actualRankLaw T) (allSecondBooks (Finset.range n) k) (actualTerminalBook T g)

theorem actualCodegreeProbability_eq_sum (T : Finset Offer) (g : Graph) (n k : ℕ) :
    actualCodegreeProbability T g n k =
      ∑ rank ∈ (actualRankLaw T).outcomes,
        if ∃ A ∈ (Finset.range n).powersetCard 2,
          k ≤ (commonNeighbors (Finset.range n) A
            (fun x y => edge x y ∈ actualRankTerminal T g rank)).card
        then (actualRankLaw T).weight rank else 0 :=
  hitProb_eq_graph_threshold (actualRankLaw T) (Finset.range n) k _

theorem actualBook_and_gate_is_seed (T : Finset Offer) (g : Graph)
    (gate : ActualRank T → Bool) (b : Book ℕ) :
    (fun f => gate f && actualTerminalBook T g f b) =
      seedHit gate (actualRankTerminal T g) (spokes b.1 b.2) := by
  funext rank
  apply Bool.eq_iff_iff.mpr
  simp only [actualTerminalBook,seedHit,bookPresent,Bool.and_eq_true,decide_eq_true_eq,survives_spokes_iff]

set_option maxHeartbeats 1300000 in
theorem actual_codegree_thresholds_from_base {cLow cHigh u : ℝ} (hcLow : 0 < cLow) (hc2 : cLow < 2)
    (hcHigh : 2 < cHigh) (hu : 0 < u) (huThin : u ≤ sharedCutEta)
    (δ dL : ℕ → ℝ) (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ (n:ℝ)^(-u))
    (T : ℕ → Finset Offer) (g : ℕ → Graph) (base : ℕ → ℕ → Graph → Prop)
    (hBase : ∀ᶠ n : ℕ in atTop, SharedCutBaseData n u (δ n) (T n) (g n) (base n))
    (hFail : Tendsto (fun n => prob (actualRankLaw (T n))
      (fun r => !actualRankGate (T n) (lowerCommonSteps n) (g n) (base n) r)) atTop (𝓝 0))
    (hLowerRate : Tendsto dL atTop (𝓝 0))
    (hLower : ∀ᶠ n : ℕ in atTop, ∀ b ∈ allSecondBooks (Finset.range n) (tipCount cLow n),
      (1-dL n)*(nominalTerminalEdge n)^(2*tipCount cLow n) ≤
      prob (actualRankLaw (T n)) (fun r =>
        graphBookHit (actualRankGate (T n) (lowerCommonSteps n) (g n) (base n))
          (actualRankTerminal (T n) (g n)) r b)) :
    Tendsto (fun n => actualCodegreeProbability (T n) (g n) n (tipCount cLow n)) atTop (𝓝 1) ∧
      Tendsto (fun n => actualCodegreeProbability (T n) (g n) n (tipCount cHigh n)) atTop (𝓝 0) := by
  let G (n : ℕ) := actualRankGate (T n) (lowerCommonSteps n) (g n) (sharedEnhancedGuard n (base n))
  let hit (n : ℕ) := actualTerminalBook (T n) (g n)
  let D (n : ℕ) := actualRankLaw (T n)
  let U (n : ℕ) := Finset.range n
  let p := nominalTerminalEdge
  have hE (e : ℝ) (he : 0 < e) :
      ∀ᶠ n : ℕ in atTop, RelativeBookSurvival (D n) (U n) (tipCount cLow n)
        (gateHit (G n) (hit n)) (p n) (dL n+(n:ℝ)⁻¹) e (1+e) :=
    eventually_shared_base_to_relative_books hcLow hu huThin he δ dL hδ T g base hBase hLower
  obtain ⟨e,hE0,hEt,hEs⟩ := eventually_diagonal_positive_error _ hE
  have hM : Tendsto (fun n : ℕ => Real.log (1+e n)/Real.log (n:ℝ)) atTop (𝓝 0) := by
    have hA : Tendsto (fun n => 1+e n) atTop (𝓝 1) := by simpa only [add_zero] using hEt.const_add 1
    have h0 := (Real.continuousAt_log (show (1:ℝ)≠0 by norm_num)).tendsto.comp hA
    simp only [Real.log_one,Function.comp_def] at h0
    have h1 := tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop))
    simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using h0.mul h1
  have hInv := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hLr : Tendsto (fun n => dL n+(n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,add_zero] using hLowerRate.add hInv
  have hL := lower_threshold_of_relative_survival hcLow hc2 (show (0:ℝ)<1/2 by norm_num)
    (show (1:ℝ) ≤ 2 by norm_num) D U Finset.card_range
    (fun n => gateHit (G n) (hit n)) p (fun n => dL n+(n:ℝ)⁻¹) e
    (fun n => 1+e n) nominal_terminal_calibration (Eventually.of_forall fun n => (hE0 n).le)
    (Eventually.of_forall fun n => add_pos (by norm_num) (hE0 n)) hLr hEt hM hEs
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
    · exact Eventually.of_forall fun n => gated_hitProb_le (D n) _ (G n) (hit n)
    · exact Eventually.of_forall fun n => (hitProb_mem_Icc (D n) _ (hit n)).2
  · have hcHi : 0 < cHigh := by linarith
    have hPure := shared_cut_pure_tracker_margins hcHi hu huThin δ hδ
    have hG : ∀ᶠ n : ℕ in atTop, CommonCutGraphData n sharedWheelOrder
        (bookSupportCap (sharedUpperRoots cHigh n) 4 (sharedUpperDepth n)) (lowerCommonSteps n)
        u (lowerCommonD n) (δ n) (lowerCommonM₀ n) (lowerCommonEll n) (T n) (g n)
          (sharedEnhancedGuard n (base n)) := by
      filter_upwards [hBase,hPure] with n hb hp
      exact shared_enhanced_guard_graph_data cHigh u (δ n) (T n) (g n) (base n) hb hp.hMass
    have hU (e' : ℝ) (he' : 0 < e') :
        ∀ᶠ n : ℕ in atTop, ∀ b ∈ allSecondBooks (U n) (tipCount cHigh n),
          prob (D n) (fun f => G n f && hit n f b) ≤ (1+e')*(p n)^(2*tipCount cHigh n) := by
      have hs := shared_integer_cut_original_rank_upper hcHi hu huThin δ hδ T g
        (fun n => sharedEnhancedGuard n (base n)) hG he'
      filter_upwards [hs] with n h nB hb
      change prob (D n) (fun f => G n f && actualTerminalBook (T n) (g n) f nB) ≤ _
      rw [actualBook_and_gate_is_seed]
      have hC := book_spokes_card hb
      rw [←hC]
      exact h _ (hC ▸ by omega) (fun A => (within_spokes_card_le A _ _ (mem_books.mp hb).1.2.le).trans (by omega))
    obtain ⟨e',_,he't,he's⟩ := eventually_diagonal_positive_error _ hU
    have hCost := eventually_shared_induced_gate_relative hcHi hu δ hδ T g base hBase
    have hBad : Tendsto (fun n => prob (D n) (fun rank => !G n rank)) atTop (𝓝 0) := by
      have hRight := hFail.add hInv
      simp only [Function.comp_def,add_zero] at hRight
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRight
      · exact Eventually.of_forall fun n => by
          unfold prob
          exact Finset.sum_nonneg (fun r hr => mul_nonneg ((D n).weight_nonneg r hr) (by cases hx : G n r <;> simp [bit,hx]))
      · filter_upwards [hCost] with n hcst
        have h := sharedEnhancedGuard_missing_probability (T n) (lowerCommonSteps n) (g n)
          (base n) (sharedInducedBad n)
        have hx := hcst 0 (Nat.zero_le _)
        rw [pow_zero,mul_one] at hx
        exact h.trans (add_le_add_right hx _)
    exact upper_threshold_of_relative_survival hcHigh (show 0 < (1/2:ℝ) by norm_num)
      D U Finset.card_range G hit p e' (nominal_terminal_calibration.mono fun _ h => h.2.1) he't hBad he's

end
end JSP960.BookJointSurvival.Timeline
