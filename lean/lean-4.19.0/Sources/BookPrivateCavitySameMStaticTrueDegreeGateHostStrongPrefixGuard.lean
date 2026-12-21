module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostMonotoneCutGuard
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMovingPair
public import BookJointSurvivalSharedInducedGate
public import BookPrivateCavityBFLStripeBootstrap
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.GlobalRankLaw JSP960.CodegreeMomentAssembly
open scoped Classical Topology BigOperators
noncomputable section

def degreeGateMovingBad (N i : ℕ) (G : Graph) : Prop :=
  ∃ u v : Fin N,u≠v ∧
    (bflSignedWeight canonicalBFLM 1 0 * sharedBFLζ N canonicalBFLM canonicalBFLGamma i)*sharedBFLD N i<
      |((allPairWedges (physicalCompleteOffers N) G (canonicalEdge u.val v.val)).card:ℝ)-sharedBFLD N i|

def degreeGateAdditionalBad (N r i : ℕ) (G : Graph) : Prop :=
  degreeGateMovingBad N i G ∨ ((BookSingleSurvival.IntegerCut.actualCut (1/7) N ≤ i) ∧ degreeGateTripleLarge N r G)

def degreeGateStrongPrefix (N r : ℕ) (a : ℝ) (i : ℕ) (G : Graph) : Prop :=
  t4ActualGood N a i G ∧ ¬degreeGateAdditionalBad N r i G

theorem degree_gate_t4_good_nonempty (N : ℕ) (hN : 12≤N) (a : ℝ) (ha : 0<a) (i : ℕ)
    (G : Graph) (hg : t4ActualGood N a i G) :
    (liveProposals (physicalCompleteOffers N) G).Nonempty := by
  obtain ⟨_,_,⟨e,he⟩,D,hD,hRows⟩ := t4_actual_good_rows N hN a i G hg
  have hN' : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have hD0 : 0<D := (Real.rpow_pos_of_pos (by linarith) _).trans_le hD
  have hx : (N:ℝ)^(-a)<1 := Real.rpow_lt_one_of_one_lt_of_neg hN' (neg_lt_zero.mpr ha)
  have hh := (mul_pos (sub_pos.mpr hx) hD0).trans_le (hRows e (List.mem_toFinset.mp he)).1
  have hne : (trackingWedges (physicalCompleteOffers N) G e).Nonempty := card_pos.mp (by exact_mod_cast hh)
  obtain ⟨q,hq⟩ := hne
  exact ⟨q,mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.1⟩⟩

theorem degree_gate_strong_prefix_base_loss {a c : ℝ} (hc : 0<c) (hca : 6*c≤a)
    (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (q : ℝ) (hq : 0≤q) :
    ∃ r : ℕ,∀ᶠ N : ℕ in atTop,
      let T := physicalCompleteOffers N
      let H := lowerCommonSteps N
      let G := physicalCompleteGraph N
      prob (actualRankLaw T) (fun u=>actualRankGate T H G (t4ActualGood N a) u &&
        !actualRankGate T H G (degreeGateStrongPrefix N r a) u)≤2*(N:ℝ)^(-q) := by
  obtain ⟨r,hr⟩ := degree_gate_actual_triple_cut_event hc hca hcw hcm q
  refine ⟨r,?_⟩
  filter_upwards [hr,eventually_bflRole_canonical_moving_pair_prefix q hq,eventually_ge_atTop (12:ℕ)] with N hTriple hMove hN
  intro T H G
  let z := physicalCompleteTrackingState N
  let stop := fun w : TrackingState=>¬t4ActualGood N a w.index w.graph
  let P := fun w : TrackingState=>degreeGateMovingBad N w.index w.graph
  let Q := fun w : TrackingState=>BookSingleSurvival.IntegerCut.actualCut (1/7) (N) ≤ w.index ∧
    t4ActualGood N a w.index w.graph ∧ degreeGateTripleLarge N r w.graph
  let B := fun i G=>t4ActualGood N a i G ∧ degreeGateAdditionalBad N r i G
  have hGuard : (fun i G=>t4ActualGood N a i G ∧ ¬B i G)=degreeGateStrongPrefix N r a := by
    funext i G
    apply propext
    unfold B degreeGateStrongPrefix
    tauto
  have h0 := actual_rank_lost_guard_le_tracking T H G (completeInitial_nodup N) (t4ActualGood N a)
    B (fun _=>0) (fun _=>0)
  rw [hGuard] at h0
  have hMono : ∀ w : TrackingState,B w.index w.graph→P w∨Q w := by
    rintro w ⟨hG,hb⟩
    rcases hb with h|⟨hI,hT⟩
    · exact Or.inl h
    · exact Or.inr ⟨hI,hG,hT⟩
  refine h0.trans ((trackingHit_mono T ∅ stop _ _ hMono H z).trans ?_)
  have hMove' : trackingHit T ∅ stop P H z≤(N:ℝ)^(-q) := by
    have hEq := trackingHit_stop_congr_until_cut T ∅ stop (fun w=>stop w∨H≤w.index) P (fun _=>True)
      H H z trivial (by simp [z,physicalCompleteTrackingState]) (fun _ _ _ _=>trivial)
      (fun w _ hw=>by simp [not_le_of_gt hw])
    rw [hEq]
    have hMon := t4_trackingHit_stop_mono T ∅ (fun w=>H≤w.index) (fun w=>stop w∨H≤w.index) P H z (fun _ h=>Or.inr h)
    exact hMon.trans hMove
  have hTriple' : trackingHit T ∅ stop Q H z≤(N:ℝ)^(-q) := by
    let k := BookSingleSurvival.IntegerCut.actualCut (1/7) N
    have hk : k≤H := degree_gate_early_cut_le_shared N hN
    have hEq := degree_gate_graph_monotone_before_stop_bad_at_cut T ∅ stop (degreeGateTripleLarge N r)
      (fun _ _ h=>degree_gate_triple_large_mono N r _ _ h) k k (H-k) z (by simp [z,physicalCompleteTrackingState])
    rw [Nat.sub_add_cancel hk] at hEq
    simp only [stop,not_not] at hEq
    change trackingHit T ∅ stop Q H z=trackingHit T ∅ stop
      (fun w=>w.index=k ∧ t4ActualGood N a w.index w.graph ∧ degreeGateTripleLarge N r w.graph) k z at hEq
    rw [hEq]
    exact hTriple
  have hSum := trackingHit_or T ∅ stop P Q H z
  exact hSum.trans ((add_le_add hMove' hTriple').trans_eq (by ring))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
