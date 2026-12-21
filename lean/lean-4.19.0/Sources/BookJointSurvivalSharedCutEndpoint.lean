module

public import BookJointSurvivalSharedGraphGuard
@[expose] public section

/-! Same accepted cut, with no inconsistent absolute-spread premise.
This is an upper on the original one-rank law on the common guard. A
probabilistic proof that this guard is typical, and the simultaneous
lower, are separate inputs. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly JSP960.CodegreeAsymptotic Filter
open scoped Topology

/-- The required wheel list is finite and fixed before the limit. It does
not grow with the order of a queried book. -/
def sharedWheelOrder : ℕ := 2^(36+1)

theorem shared_wheel_analytic_parameters {u : ℝ} (hu : 0 < u) :
    3 ≤ sharedWheelOrder ∧
    1 ≤ (2*sharedCutEta)*((2^36-1:ℕ):ℝ) ∧
    ∃ k : ℕ, 8 ≤ (u/(2*(sharedWheelOrder:ℝ)))*(k:ℝ) := by
  refine ⟨by norm_num [sharedWheelOrder],by norm_num [sharedCutEta],?_⟩
  let v := u/(2*(sharedWheelOrder:ℝ))
  have hv : 0 < v := by unfold v sharedWheelOrder; positivity
  obtain ⟨k,h⟩ := exists_nat_ge (8/v)
  exact ⟨k, (div_le_iff₀ hv).mp h |>.trans_eq (mul_comm _ _)⟩

set_option maxHeartbeats 1000000 in
theorem shared_integer_cut_original_rank_upper
    {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (huThin : u ≤ sharedCutEta)
    (δ : ℕ → ℝ) (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ (n:ℝ)^(-u))
    (T : ℕ → Finset Offer) (g : ℕ → Graph) (good : ℕ → ℕ → Graph → Prop)
    (hGraph : ∀ᶠ n : ℕ in atTop, CommonCutGraphData n sharedWheelOrder
      (bookSupportCap (sharedUpperRoots c n) 4 (sharedUpperDepth n)) (lowerCommonSteps n)
      u (lowerCommonD n) (δ n) (lowerCommonM₀ n) (lowerCommonEll n) (T n) (g n) (good n))
    {εout : ℝ} (hOut : 0 < εout) :
    ∀ᶠ n : ℕ in atTop, ∀ F : Finset Edge, F.card ≤ 4*tipCount c n →
      (∀ U, (within U F).card ≤ 4*U.card) →
      prob (actualRankLaw (T n))
        (seedHit (actualRankGate (T n) (lowerCommonSteps n) (g n) (good n))
          (actualRankTerminal (T n) (g n)) F) ≤
            (1+εout)*((Real.sqrt (2*(n:ℝ)))⁻¹)^F.card := by
  obtain ⟨hj,hj',k,hk⟩ := shared_wheel_analytic_parameters hu
  obtain ⟨hEta,hWidth⟩ := shared_integer_width_conditions hc hu δ hδ
  obtain ⟨hN,hC,hZ⟩ := chosen_sparse_a4_width_gaps
  have hTracker := shared_cut_tracker_from_common_graph_data hc hu huThin δ hδ 36 k hj hj' hk T g good hGraph
  exact eventually_padded_original_rank_upper 4 (sharedUpperRoots c) sharedUpperDepth sharedUpperDepth
    sharedUpperRows sharedUpperHalfDepth sharedUpperCandidates lowerCommonSteps lowerCommonD δ
    (fun n => (n:ℝ)^(u/16)) lowerCommonM₀ lowerCommonEll T g good hu
    (huThin.trans (by norm_num [sharedCutEta])) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [sharedUpperTheta]) hN hC hZ hTracker hWidth hEta εout hOut

end JSP960.BookJointSurvival.Timeline
