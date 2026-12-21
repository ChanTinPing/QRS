module

public import BookJointSurvivalSharedCutEndpoint
public import RemovalTerminalLawEarlyTrackingInducedHorizon
@[expose] public section

/-! Transfer a stopped bad-state bound to the very same accepted trace
used in the original-rank estimate. No conditioning on reaching the cut
or on the guard; a path that died early is already outside the guard. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture JointRankLaw RankPermutation
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance : DecidableEq Offer := Classical.decEq _

def traceVisits (bad : ℕ → Graph → Prop) : {h : ℕ} → ℕ → Graph → PrefixTrace h → Prop
  | 0,i,g,_ => bad i g
  | _+1,i,g,w => bad i g ∨ w.1.isSome ∧ traceVisits bad (i+1) (PrefixMixture.advance g w.1) w.2

theorem traceGood_with_new_avoid (base bad : ℕ → Graph → Prop) (h i : ℕ)
    (g : Graph) (w : PrefixTrace h) :
    traceGood (fun i H => base i H ∧ ¬bad i H) i g w ↔
      traceGood base i g w ∧ ¬traceVisits bad i g w := by
  induction h generalizing i g with
  | zero => rfl
  | succ h ih =>
    simp only [traceGood,traceVisits,ih]
    tauto

theorem actual_rank_gate_with_new_avoid (T : Finset Offer) (h : ℕ) (g : Graph)
    (base bad : ℕ → Graph → Prop) (r : ActualRank T) :
    actualRankGate T h g (fun i H => base i H ∧ ¬bad i H) r = true ↔
      actualRankGate T h g base r = true ∧
      ¬traceVisits bad 0 g (acceptedTrace h (scan g (rankList r)).2) := by
  simp only [actualRankGate,decide_eq_true_eq]
  exact traceGood_with_new_avoid base bad h 0 g _

private theorem prefix_event_le_one {X : Type*} (Q : OutcomeLaw X) (f : X → Bool) :
    prob Q f ≤ 1 := by
  unfold prob
  rw [← Q.total]
  refine Finset.sum_le_sum fun a ha => ?_
  have h : bit (f a) ≤ 1 := by cases hf : f a <;> simp [bit]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (Q.weight_nonneg a ha)

set_option maxHeartbeats 750000 in
theorem prefix_tree_bad_le_tracking_hit (T : Finset Offer) (base bad : ℕ → Graph → Prop)
    (h : ℕ) (z : TrackingState) :
    prob (prefixLaw T h z.graph) (fun w => decide (traceGood base z.index z.graph w ∧
      traceVisits bad z.index z.graph w)) ≤
      trackingHit T ∅ (fun v => ¬base v.index v.graph) (fun v => bad v.index v.graph) h z := by
  induction h generalizing z with
  | zero =>
    by_cases hb : bad z.index z.graph
    · rw [trackingHit_now T ∅ _ _ 0 z hb]
      exact prefix_event_le_one _ _
    · simpa only [traceVisits,hb,and_false,decide_false,prob,bit,Bool.false_eq_true,ite_false,
        mul_zero,Finset.sum_const_zero] using trackingHit_nonneg T ∅
          (fun v => ¬base v.index v.graph) (fun v => bad v.index v.graph) 0 z
  | succ h ih =>
    by_cases hb : bad z.index z.graph
    · rw [trackingHit_now T ∅ _ _ (h+1) z hb]
      exact prefix_event_le_one _ _
    by_cases ha : base z.index z.graph
    · have hChoices : ordinaryChoices T z.graph ∅ = liveProposals T z.graph := by
        ext t
        simp [ordinaryChoices,liveProposals,touches]
      let F (a : Option Offer) (w : PrefixTrace h) : ℝ :=
        bit (decide (traceGood base z.index z.graph (h:=h+1) ⟨a,w⟩ ∧
          traceVisits bad z.index z.graph (h:=h+1) ⟨a,w⟩))
      change mean (compoundLaw (liveChoice T z.graph) (fun a => prefixLaw T h (PrefixMixture.advance z.graph a)))
        (fun x => F x.1 x.2) ≤ _
      rw [compound_mean _ _ F,liveChoice_mean]
      by_cases hLive : (liveProposals T z.graph).Nonempty
      · rw [ite_eq_left hLive,trackingHit_go T ∅ _ _ h z hb (by simpa only [not_not] using ha)
          (hChoices.symm ▸ hLive),hChoices]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro t ht
        have hI := ih (trackingNext T ∅ z t)
        have hh : ∀ w : PrefixTrace h, F (some t) w = bit (decide
            (traceGood base (z.index+1) (removeOffer z.graph t) w ∧
             traceVisits bad (z.index+1) (removeOffer z.graph t) w)) := by
          intro w
          simp [F,traceGood,traceVisits,ha,hb,PrefixMixture.advance]
        rw [funext hh]
        exact hI
      · rw [ite_eq_right hLive,trackingHit_stop T ∅ _ _ (h+1) z hb (Or.inr (by rwa [hChoices]))]
        simp [F,mean,traceGood,bit]
    · have hz : ∀ w : PrefixTrace (h+1), ¬(traceGood base z.index z.graph w ∧
          traceVisits bad z.index z.graph w) := fun w hw => ha hw.1.1
      simpa only [prob,hz,decide_false,bit,Bool.false_eq_true,ite_false,mul_zero,Finset.sum_const_zero]
        using trackingHit_nonneg T ∅ (fun v => ¬base v.index v.graph)
          (fun v => bad v.index v.graph) (h+1) z

end
end JSP960.BookJointSurvival.Timeline
