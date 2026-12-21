module

public import BookPrivateCavitySameMStaticPositiveT4ActualCut
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation AnnealFixed RankPermutation IntegerCut Filter
open scoped Topology BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
def portableLiveRowGuard (η : ℝ) (n : ℕ) (δ : ℝ) (i : ℕ) (G : Graph) : Prop :=
  i ≤ actualCut η n ∧ CompleteAcceptedAt n i G ∧
    ∀ e ∈ G.toFinset,
      |((edgeHitChoices (liveProposals (physicalCompleteOffers n) G) e).card:ℝ) -
        wheelCutDensity n (lowerCommonM₀ n) i| ≤ δ*wheelCutDensity n (lowerCommonM₀ n) i

set_option maxHeartbeats 900000 in
theorem t4_eventually_portable_superwheel_gate {a η : ℝ} (ha : 0 < a)
    (haThin : a ≤ 2*η) (hη : η<1/2) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (extra : ℕ→Graph→Prop) (ρ : ℝ),
      trackingHit (physicalCompleteOffers n) ∅ (fun v => actualCut η n ≤ v.index)
        (fun v => ¬(portableLiveRowGuard η n ((n:ℝ)^(-a)) v.index v.graph ∧ extra v.index v.graph))
          (actualCut η n) (physicalCompleteTrackingState n) ≤ ρ →
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r => !actualRankGate
        (physicalCompleteOffers n) (actualCut η n) (physicalCompleteGraph n)
        (fun i G => (portableLiveRowGuard η n ((n:ℝ)^(-a)) i G ∧ extra i G) ∧
          wheelGuard n (actualCut η n) R (lowerCommonM₀ n) ((n:ℝ)^(-a/4)) i G) r) ≤
        ρ + (n:ℝ)*(R+1:ℕ)*(n:ℝ)^(-Real.log n) := by
  have h := eventually_integerCut_logSquared_wheel_prefix R ha haThin
    hη
  filter_upwards [h] with n hW
  intro extra
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := actualCut η n
  let G (i : ℕ) (G : Graph) := portableLiveRowGuard η n ((n:ℝ)^(-a)) i G ∧ extra i G
  let W := wheelGuard n H R (lowerCommonM₀ n) ((n:ℝ)^(-a/4))
  let s := physicalCompleteTrackingState n
  have hState (z : TrackingState) (hz : G z.index z.graph) (_ : z.index < H) :
      z.graph.Nodup ∧ wheelCutMass (lowerCommonM₀ n) z.index = (z.graph.toFinset.card:ℝ) ∧
      (∀ e ∈ z.graph.toFinset,e.1 ≠ e.2) ∧
      (∀ t, Eligible z.graph t → t ∈ T) ∧
      (∀ e ∈ z.graph.toFinset,
        |((edgeHitChoices (liveProposals T z.graph) e).card:ℝ)-wheelCutDensity n (lowerCommonM₀ n) z.index|
          ≤ (n:ℝ)^(-a)*wheelCutDensity n (lowerCommonM₀ n) z.index) := by
    obtain ⟨_,hS,hR⟩ := hz.1
    have hs : physicalCompleteStateOK n z := hS
    exact ⟨hs.1,physicalCompleteStateOK_realMass hs,
      fun e he => (hs.2.2 e (List.mem_toFinset.mp he)).1.ne,
      fun t ht => physicalCompleteStateOK_pool hs ht,hR⟩
  intro ρ hρ
  have hWheel := hW T G s rfl ρ hState hρ
  change 1-ρ-(n:ℝ)*(R+1:ℕ)*(n:ℝ)^(-Real.log n) ≤
    guardedQueryMass T ∅ (fun i g => G i g ∧ W i g) (fun _ => 1) H 0 g at hWheel
  have hPass := hWheel.trans_eq (actual_rank_gate_prob_eq_guarded_unit T H g
    (completeInitial_nodup n) (fun i g => G i g ∧ W i g)).symm

  have hComp := actual_gate_probability_complement (actualRankLaw T)
    (actualRankGate T H g (fun i g => G i g ∧ W i g))
  change prob (actualRankLaw T) (fun r=>!actualRankGate T H g (fun i g=>G i g ∧ W i g) r) ≤ _
  linarith only [hPass,hComp]

#print axioms t4_eventually_portable_superwheel_gate
end
end JSP960.BookPrivateCavity.SameM
