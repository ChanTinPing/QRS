module

public import BookJointSurvivalFiniteUpper
@[expose] public section

/-! The stopped physical upper controls the original uniform triangle
deletion law on its actual accepted history. The enabled catalogue is
constructed from the complete live one, not sampled independently. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Catalog PrefixMixture
open JSP960.BookSingleSurvival.RankPermutation JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.GlobalRankLaw JSP960.RemovalTerminalLaw
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq _

noncomputable def prefixEnabled (T : Finset Offer) (g : Graph) {steps : ℕ}
    (F : Finset Edge) (w : PrefixTrace steps) : List Offer :=
  (suffixCatalog T (host g w)).filter (enabled F)

theorem prefixEnabled_eligible (T : Finset Offer) (g : Graph) {steps : ℕ}
    (F : Finset Edge) (w : PrefixTrace steps) (a : Offer) (ha : a ∈ prefixEnabled T g F w) :
    Eligible (host g w) a := by
  have h := List.mem_filter.mp ha
  have ha : a ∈ liveProposals T (host g w) := Finset.mem_toList.mp h.1
  exact (Finset.mem_filter.mp ha).2

theorem prefixEnabled_kept (T : Finset Offer) (g : Graph) {steps : ℕ}
    (F : Finset Edge) (w : PrefixTrace steps) (a : Offer) (ha : a ∈ prefixEnabled T g F w) :
    enabled F a = true := (List.mem_filter.mp ha).2

theorem prefixEnabled_nodup (T : Finset Offer) (g : Graph) {steps : ℕ}
    (F : Finset Edge) (w : PrefixTrace steps) :
    (prefixEnabled T g F w).Nodup := (suffixCatalog_nodup T _).filter _

set_option maxHeartbeats 600000 in
theorem original_rank_seed_le_physical (T : Finset Offer) (steps : ℕ) (g : Graph)
    (hg : g.Nodup) (good : PrefixTrace steps → Bool) (F : Finset Edge)
    {m : ℕ} (e : Fin m ≃ OfferType T.toList) :
    prob (rankOutcomeLaw e) (fun r =>
      seedHit good (fun _ => terminalGraph g Subtype.val r) F
        (acceptedTrace steps (scan g (rankList r)).2)) ≤
    mixedClockMass (prefixLaw T steps g) (fun h => offerClock (prefixEnabled T g F h))
      (suffixQuery (host g) (prefixEnabled T g F) good F) := by
  classical
  let q : PrefixTrace steps → Graph → Bool := fun w H => good w && decide (survives F H)
  have hm := mixed_joint_probability_eq_one_rank T steps g hg q e
  change prob (rankOutcomeLaw e) (fun r =>
    q (acceptedTrace steps (scan g (rankList r)).2) (terminalGraph g Subtype.val r)) ≤ _
  rw [← hm]
  change mean (compoundLaw (prefixLaw T steps g) (fun w => suffixLaw T (host g w)))
    (fun x => bit (q x.1 (suffixTerminal T (host g x.1) x.2))) ≤ _
  rw [compound_mean (prefixLaw T steps g) (fun w => suffixLaw T (host g w))
    (fun w x => bit (q w (suffixTerminal T (host g w) x)))]
  unfold mean mixedClockMass
  refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_
    ((prefixLaw T steps g).weight_nonneg w hw)
  let H := host g w
  let os := suffixCatalog T H
  let M := orderedEvent os (fun l => q w (scan H l).1 = true)
  have ht := orderedEvent_mass_eq_uniform_rank os (fun l => q w (scan H l).1)
  change prob (suffixLaw T H) (fun x => q w (suffixTerminal T H x)) ≤ _
  change (offerClock os M).toReal = prob (suffixLaw T H)
    (fun x => q w (suffixTerminal T H x)) at ht
  rw [← ht]
  by_cases h : good w = true
  · have hM : M = orderedEvent os (fun l => survives F (scan H l).1) := by
      ext x
      rw [orderedEvent_mem_iff,orderedEvent_mem_iff]
      simp [q,h]
    rw [hM]
    change (offerClock os _).toReal ≤
      (offerClock (os.filter (enabled F)) (suffixQuery (host g) (prefixEnabled T g F) good F w)).toReal
    have hh := true_ordered_seed_mass_le_enabled H (host_nodup g hg w) os
      (suffixCatalog_nodup T H) F
    have hFin : (offerClock (os.filter (enabled F))
      (orderedEvent (os.filter (enabled F)) (fun l => survives F (scan H l).1))) ≠ ∞ := by
      unfold offerClock PriorityClockLaw.clockMeasure
      exact measure_ne_top _ _
    simpa only [suffixQuery,h,ite_true,H,prefixEnabled,os] using ENNReal.toReal_mono hFin hh
  · have he : M = ∅ := by
      ext x
      rw [orderedEvent_mem_iff]
      simp [q,h]
    rw [he,measure_empty,ENNReal.toReal_zero]
    exact ENNReal.toReal_nonneg

end JSP960.BookJointSurvival.Timeline

