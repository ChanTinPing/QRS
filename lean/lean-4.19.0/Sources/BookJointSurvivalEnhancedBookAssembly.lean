module

public import BookJointSurvivalRelativeInducedSlack
@[expose] public section

/-! A book lower on the base codegree/wheel guard transfers to the
same strengthened guard as the two-book upper. No polynomial
probability is divided by the rare survival probability. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly JSP960.CodegreeAsymptotic JSP960.CodegreeDistinctOverlap Filter
open scoped Topology BigOperators
noncomputable section

theorem prob_and_gate_change {W : Type*} (Q : OutcomeLaw W) (old new P : W → Bool) :
    prob Q (fun w => old w && P w) ≤ prob Q (fun w => new w && P w) +
      prob Q (fun w => old w && !new w) := by
  unfold prob
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w hw
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg w hw)
  cases ho : old w <;> cases hn : new w <;> cases hp : P w <;>
    norm_num [bit,ho,hn,hp]

theorem sharedEnhancedGuard_missing_probability (T : Finset Offer) (steps : ℕ) (g : Graph)
    (base bad : ℕ → Graph → Prop) :
    prob (actualRankLaw T) (fun rank => !actualRankGate T steps g
      (fun i H => base i H ∧ ¬bad i H) rank) ≤
      prob (actualRankLaw T) (fun rank => !actualRankGate T steps g base rank) +
      prob (actualRankLaw T) (fun rank => actualRankGate T steps g base rank &&
        !actualRankGate T steps g (fun i H => base i H ∧ ¬bad i H) rank) := by
  unfold prob
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r hr
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ ((actualRankLaw T).weight_nonneg r hr)
  cases h0 : actualRankGate T steps g base r <;>
    cases h1 : actualRankGate T steps g (fun i H => base i H ∧ ¬bad i H) r <;>
    norm_num [bit,h0,h1]

set_option maxHeartbeats 850000 in
theorem eventually_shared_base_to_relative_books {c u ε : ℝ} (hc : 0 < c) (hu : 0 < u)
    (huThin : u ≤ sharedCutEta) (hε : 0 < ε)
    (δ dL : ℕ → ℝ) (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ (n:ℝ)^(-u))
    (T : ℕ → Finset Offer) (g : ℕ → Graph) (base : ℕ → ℕ → Graph → Prop)
    (hBase : ∀ᶠ n : ℕ in atTop, SharedCutBaseData n u (δ n) (T n) (g n) (base n))
    (hLower : ∀ᶠ n : ℕ in atTop, ∀ book ∈ allSecondBooks (Finset.range n) (tipCount c n),
      (1-dL n)*((Real.sqrt (2*(n:ℝ)))⁻¹)^(2*tipCount c n) ≤
        prob (actualRankLaw (T n)) (fun r =>
          graphBookHit (actualRankGate (T n) (lowerCommonSteps n) (g n) (base n))
            (actualRankTerminal (T n) (g n)) r book)) :
    ∀ᶠ n : ℕ in atTop,
      RelativeBookSurvival (actualRankLaw (T n)) (Finset.range n) (tipCount c n)
        (graphBookHit (actualRankGate (T n) (lowerCommonSteps n) (g n) (sharedEnhancedGuard n (base n)))
          (actualRankTerminal (T n) (g n)))
        ((Real.sqrt (2*(n:ℝ)))⁻¹) (dL n+(n:ℝ)⁻¹) ε (1+ε) := by
  have hPure := shared_cut_pure_tracker_margins hc hu huThin δ hδ
  have hG : ∀ᶠ n : ℕ in atTop, CommonCutGraphData n sharedWheelOrder
      (bookSupportCap (sharedUpperRoots c n) 4 (sharedUpperDepth n)) (lowerCommonSteps n)
      u (lowerCommonD n) (δ n) (lowerCommonM₀ n) (lowerCommonEll n) (T n) (g n)
        (sharedEnhancedGuard n (base n)) := by
    filter_upwards [hBase,hPure] with n hb hp
    exact shared_enhanced_guard_graph_data c u (δ n) (T n) (g n) (base n) hb hp.hMass
  have hU := shared_integer_cut_original_rank_upper hc hu huThin δ hδ T g
    (fun n => sharedEnhancedGuard n (base n)) hG hε
  have hCost := eventually_shared_induced_gate_relative hc hu δ hδ T g base hBase
  filter_upwards [hLower,hCost,hU] with n hl hcst hUp
  apply sparse_book_count_from_common_rank (T n) (lowerCommonSteps n) (g n)
    (sharedEnhancedGuard n (base n)) (Finset.range n) (tipCount c n)
    ((Real.sqrt (2*(n:ℝ)))⁻¹) (dL n+(n:ℝ)⁻¹) ε _ hUp
  intro b hb
  let old := actualRankGate (T n) (lowerCommonSteps n) (g n) (base n)
  let new := actualRankGate (T n) (lowerCommonSteps n) (g n) (sharedEnhancedGuard n (base n))
  let P := fun w => bookPresent (fun x y => edge x y ∈ actualRankTerminal (T n) (g n) w) b
  have hCompare := prob_and_gate_change (actualRankLaw (T n)) old new P
  have hPay := hcst (2*tipCount c n) (show 2*tipCount c n ≤ sharedUpperRoots c n by
    unfold sharedUpperRoots; omega)
  have hOld := hl b hb
  change (1-dL n)*((Real.sqrt (2*(n:ℝ)))⁻¹)^(2*tipCount c n) ≤
    prob (actualRankLaw (T n)) (fun w => old w && P w) at hOld
  change prob (actualRankLaw (T n)) (fun w => old w && !new w) ≤
    (n:ℝ)⁻¹*((Real.sqrt (2*(n:ℝ)))⁻¹)^(2*tipCount c n) at hPay
  change (1-(dL n+(n:ℝ)⁻¹))*((Real.sqrt (2*(n:ℝ)))⁻¹)^(2*tipCount c n) ≤
    prob (actualRankLaw (T n)) (fun w => new w && P w)
  nlinarith only [hCompare,hPay,hOld]

end
end JSP960.BookJointSurvival.Timeline
