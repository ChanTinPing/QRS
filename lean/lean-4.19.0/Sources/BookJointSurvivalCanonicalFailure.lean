module

public import BookJointSurvivalCanonicalGuard
public import BookJointSurvivalConditionalThreshold
@[expose] public section

/-! Exact transfer of a stopped physical tracking failure to the
original finite ranking experiment. A good state cannot run out of
triangles before the cut; this is proved from its positive live row. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival PrefixMixture JointRankLaw RankPermutation Catalog IntegerCut
open JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity Filter
open scoped Topology BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance : DecidableEq Offer := Classical.decEq _

theorem rank_accepted_prefix_probability (T : Finset Offer) (steps : ℕ) (g : Graph)
    (hg : g.Nodup) (f : PrefixTrace steps → Bool) :
    prob (actualRankLaw T) (fun r => f (acceptedTrace steps (scan g (rankList r)).2)) =
      prob (prefixLaw T steps g) f := by
  let e := (Fintype.equivFin (OfferType T.toList)).symm
  let q : PrefixTrace steps → Graph → Bool := fun w _ => f w
  change prob (rankOutcomeLaw e) (fun r =>
    q (acceptedTrace steps (scan g (rankList r)).2) (terminalGraph g Subtype.val r)) = _
  rw [←mixed_joint_probability_eq_one_rank T steps g hg q e]
  change mean (compoundLaw (prefixLaw T steps g) (fun w => suffixLaw T (host g w)))
      (fun x => bit (f x.1)) = _
  rw [compound_mean (prefixLaw T steps g) (fun w => suffixLaw T (host g w)) (fun w _ => bit (f w))]
  unfold mean prob
  apply Finset.sum_congr rfl
  intro w hw
  congr 1
  dsimp only
  rw [←Finset.sum_mul,(suffixLaw T (host g w)).total,one_mul]

set_option maxHeartbeats 900000 in
theorem prefix_bad_trace_eq_tracking_no_exhaustion (T : Finset Offer)
    (R good : ℕ → Graph → Prop)
    (hStep : ∀ i G t, R i G → t ∈ liveProposals T G → R (i+1) (removeOffer G t))
    (hLive : ∀ i G, R i G → good i G → (liveProposals T G).Nonempty)
    (steps : ℕ) (z : TrackingState) (hr : R z.index z.graph) :
    prob (prefixLaw T steps z.graph) (fun w => !decide (traceGood good z.index z.graph w)) =
      trackingHit T ∅ (fun _ => False) (fun v => ¬good v.index v.graph) steps z := by
  classical
  have hEq (g : Graph) : ordinaryChoices T g ∅ = liveProposals T g := by
    ext t
    simp [ordinaryChoices,liveProposals,touches]
  induction steps generalizing z with
  | zero =>
    rw [trackingHit_zero]
    by_cases h : good z.index z.graph <;> simp [trackingBit,traceGood,h,prefixLaw,prob,bit]
    exact Finset.card_singleton ()
  | succ steps ih =>
    by_cases h : good z.index z.graph
    · let Q (a : Option Offer) (w : PrefixTrace steps) : ℝ :=
        bit (!decide (traceGood good z.index z.graph (h:=steps+1) ⟨a,w⟩))
      have hl := hLive z.index z.graph hr h
      change mean (compoundLaw (liveChoice T z.graph) (fun a => prefixLaw T steps (PrefixMixture.advance z.graph a)))
        (fun x => Q x.1 x.2) = _
      rw [compound_mean _ _ Q,liveChoice_mean,ite_eq_left hl,
        trackingHit_go T ∅ _ _ steps z (by simpa only [not_not] using h) (by simp) ((hEq z.graph).symm ▸ hl),hEq]
      apply congrArg (fun a : ℝ => a/((liveProposals T z.graph).card:ℝ))
      apply Finset.sum_congr rfl
      intro t ht
      change mean (prefixLaw T steps (removeOffer z.graph t)) (Q (some t)) = _
      have hA := ih (trackingNext T ∅ z t) (hStep z.index z.graph t hr ht)
      have hh : ∀ w : PrefixTrace steps, Q (some t) w =
          bit (!decide (traceGood good (z.index+1) (removeOffer z.graph t) w)) := by
        intro w
        simp [Q,traceGood,h,PrefixMixture.advance]
      rw [funext hh]
      exact hA
    · rw [trackingHit_now T ∅ _ _ (steps+1) z h]
      have h0 : ∀ w : PrefixTrace (steps+1), ¬traceGood good z.index z.graph w :=
        fun w hw => h hw.1
      simp only [prob,h0,decide_false,Bool.not_false,bit,ite_true,mul_one,(prefixLaw T (steps+1) z.graph).total]

theorem canonical_criterion_cannot_stall {n i : ℕ} {u δ : ℝ} {G : Graph} (hn : 12 ≤ n)
    (hδ : δ < 1) (hR : CompleteAcceptedAt n i G)
    (hC : canonicalTrackCriterion n u δ i G) :
    (liveProposals (completeTriangleRoster n) G).Nonempty := by
  obtain ⟨hi,hRows,_⟩ := hC
  obtain ⟨_,hM,_⟩ := complete_accepted_geometry hR
  obtain ⟨hL,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le (by norm_num [sharedCutEta]) hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm : 0 < lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ) :=
    (Real.rpow_pos_of_pos hn0 _).trans_le hL
  have hm₀ : 0 < lowerCommonM₀ n := by linarith [Nat.cast_nonneg (α:=ℝ) (lowerCommonSteps n)]
  have hni : (i:ℝ) ≤ (lowerCommonSteps n:ℝ) := by exact_mod_cast hi
  have hp : 0 < (lowerCommonM₀ n-3*(i:ℝ))/lowerCommonM₀ n := div_pos (by linarith) hm₀
  have hg : G.toFinset.Nonempty := by
    by_contra! hh
    rw [hh,Finset.card_empty,Nat.cast_zero] at hM
    linarith
  obtain ⟨e,he⟩ := hg
  have hPos : 0 < ((trackingWedges (completeTriangleRoster n) G e).card:ℝ) :=
    (mul_pos (sub_pos.mpr hδ) (mul_pos hn0 (pow_pos hp 2))).trans_le
        (hRows e (List.mem_toFinset.mp he)).1
  have hW : (trackingWedges (completeTriangleRoster n) G e).Nonempty := Finset.card_pos.mp (by exact_mod_cast hPos)
  obtain ⟨t,ht⟩ := hW
  obtain ⟨hMem,hA,_⟩ := Finset.mem_filter.mp ht
  exact ⟨t,Finset.mem_filter.mpr ⟨hMem,hA⟩⟩

theorem canonical_base_failure_eq_physical_hit {n : ℕ} (hn : 12 ≤ n) (u δ : ℝ)
    (hδ : δ < 1) :
    prob (actualRankLaw (physicalCompleteOffers n)) (fun r => !actualRankGate (physicalCompleteOffers n)
      (lowerCommonSteps n) (physicalCompleteGraph n) (canonicalBaseGuard n u δ) r) =
      trackingHit (physicalCompleteOffers n) ∅ (fun _ => False)
        (fun v => ¬canonicalTrackCriterion n u δ v.index v.graph)
        (lowerCommonSteps n) (physicalCompleteTrackingState n) := by
  simp only [complete_actual_gate_iff_criterion]
  have h := rank_accepted_prefix_probability (physicalCompleteOffers n) (lowerCommonSteps n)
    (physicalCompleteGraph n) (completeInitial_nodup n)
    (fun w => !decide (traceGood (canonicalTrackCriterion n u δ) 0 (physicalCompleteGraph n) w))
  unfold actualRankGate
  rw [h]
  exact prefix_bad_trace_eq_tracking_no_exhaustion _ (CompleteAcceptedAt n) (canonicalTrackCriterion n u δ)
    (fun i G t hR ht => CompleteAcceptedAt.step hR (Finset.mem_filter.mp ht).2)
    (fun i G hR hQ => canonical_criterion_cannot_stall hn hδ hR hQ)
    (lowerCommonSteps n) (physicalCompleteTrackingState n) CompleteAcceptedAt.start

end
end JSP960.BookJointSurvival.Timeline
