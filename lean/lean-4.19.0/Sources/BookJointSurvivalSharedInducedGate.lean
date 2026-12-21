module

public import BookJointSurvivalTrackerBadEvent
@[expose] public section

/-! The induced-set strengthening of the common guard costs only a
stopped true-prefix bad event. This proof transfers the bad probability
to the same finite ranking measure used for its terminal queries. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture JointRankLaw RankPermutation Catalog
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance : DecidableEq Offer := Classical.decEq _

theorem actual_rank_lost_guard_le_tracking (T : Finset Offer) (steps : ℕ) (g : Graph)
    (hg : g.Nodup) (base bad : ℕ → Graph → Prop) (q z : Edge → ℝ) :
    prob (actualRankLaw T) (fun r => actualRankGate T steps g base r &&
      !actualRankGate T steps g (fun i H => base i H ∧ ¬bad i H) r) ≤
      trackingHit T ∅ (fun v => ¬base v.index v.graph) (fun v => bad v.index v.graph) steps
        ⟨g,0,q,z⟩ := by
  let f : PrefixTrace steps → Bool := fun w =>
    decide (traceGood base 0 g w ∧ traceVisits bad 0 g w)
  let c : PrefixTrace steps → Graph → Bool := fun w _ => f w
  let e := (Fintype.equivFin (OfferType T.toList)).symm
  have heq : (fun r : ActualRank T => actualRankGate T steps g base r &&
      !actualRankGate T steps g (fun i H => base i H ∧ ¬bad i H) r) =
      fun r => c (acceptedTrace steps (scan g (rankList r)).2) (terminalGraph g Subtype.val r) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.not_eq_true',c,f,decide_eq_true_eq,actualRankGate,
      decide_eq_false_iff_not,traceGood_with_new_avoid]
    tauto
  rw [heq]
  change prob (rankOutcomeLaw e) _ ≤ _
  rw [←mixed_joint_probability_eq_one_rank T steps g hg c e]
  have hm : prob (mixedLaw T steps g) (fun x => c x.1 (suffixTerminal T (host g x.1) x.2)) =
      prob (prefixLaw T steps g) f := by
    change mean (compoundLaw (prefixLaw T steps g) (fun w => suffixLaw T (host g w)))
      (fun x => bit (f x.1)) = _
    rw [compound_mean (prefixLaw T steps g) (fun w => suffixLaw T (host g w)) (fun w _ => bit (f w))]
    unfold mean prob
    apply Finset.sum_congr rfl
    intro w hw
    congr 1
    dsimp only
    rw [←Finset.sum_mul,(suffixLaw T (host g w)).total,one_mul]
  rw [hm]
  exact prefix_tree_bad_le_tracking_hit T base bad steps ⟨g,0,q,z⟩

def badInducedSet (V : Finset ℕ) (steps : ℕ) (m₀ : ℝ) (i : ℕ) (G : Graph) : Prop :=
  i ≤ steps ∧ ∃ U : Finset ℕ, U ⊆ V ∧ 2 ≤ U.card ∧
    2*((m₀-3*(i:ℝ))/m₀)*(U.card:ℝ)^2 +
      1728*(U.card:ℝ)*Real.log V.card ≤ (inducedTrackCount (inducedGuardEdges U) G:ℝ)

set_option maxHeartbeats 800000 in
theorem actual_rank_induced_gate_cost (T : Finset Offer) (V : Finset ℕ)
    (steps : ℕ) (g : Graph) (hg : g.Nodup) (base : ℕ → Graph → Prop)
    (m₀ δ : ℝ) (hV : 1 ≤ V.card)
    (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(steps:ℝ))
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hδlog : δ*(Real.log m₀ - Real.log (m₀-3*(steps:ℝ))) ≤ 1/64)
    (hgood : ∀ i G, base i G → i < steps → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧
      ∃ D > 0, ∀ e ∈ G, (1-δ)*D ≤ ((trackingWedges T G e).card:ℝ) ∧
        ((trackingWedges T G e).card:ℝ) ≤ (1+δ)*D) :
    prob (actualRankLaw T) (fun r => actualRankGate T steps g base r &&
      !actualRankGate T steps g (fun i H => base i H ∧ ¬badInducedSet V steps m₀ i H) r) ≤
      ((steps:ℝ)+1)*V.card*Real.exp (-4*Real.log V.card) := by
  let z : TrackingState := ⟨g,0,fun _ => 0,fun _ => 0⟩
  let stop : TrackingState → Prop := fun v => ¬base v.index v.graph
  let I := Finset.range (steps+1) ×ˢ Finset.Icc 2 V.card
  let P (v : TrackingState) := ∃ ix ∈ I, v.index=ix.1 ∧
    ∃ U ∈ V.powersetCard ix.2,
      2*((m₀-3*(ix.1:ℝ))/m₀)*(ix.2:ℝ)^2+
        1728*(ix.2:ℝ)*Real.log V.card ≤ (inducedTrackCount (inducedGuardEdges U) v.graph:ℝ)
  have hb : ∀ v, badInducedSet V steps m₀ v.index v.graph → P v := by
    rintro v ⟨hi,U,hUV,hMin,hMax⟩
    refine ⟨(v.index,U.card),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
       Finset.mem_Icc.mpr ⟨hMin,Finset.card_le_card hUV⟩⟩,rfl,U,Finset.mem_powersetCard.mpr ⟨hUV,rfl⟩,hMax⟩
  have hq : ∀ v, ¬stop v → v.index < steps → v.graph.Nodup ∧
      (v.graph.toFinset.card:ℝ)=m₀-3*(v.index:ℝ) ∧
      ∃ D > 0, ∀ e ∈ v.graph, (1-δ)*D ≤ ((trackingWedges T v.graph e).card:ℝ) ∧
        ((trackingWedges T v.graph e).card:ℝ) ≤ (1+δ)*D := by
    intro v hv hstep
    exact hgood _ _ (Classical.byContradiction hv) hstep
  have hB := inducedTracking_hit_all_times_sizes T V stop m₀ δ steps z hV hm₀ hm rfl hδ hδ' hδlog hq
  apply (actual_rank_lost_guard_le_tracking T steps g hg base
    (badInducedSet V steps m₀) (fun _ => 0) (fun _ => 0)).trans
  exact (trackingHit_mono T ∅ stop _ P hb steps z).trans hB

end
end JSP960.BookJointSurvival.Timeline
