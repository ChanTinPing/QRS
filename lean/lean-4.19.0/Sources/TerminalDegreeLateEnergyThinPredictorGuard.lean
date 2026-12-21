module

public import TerminalDegreeLateEnergyThinPredictorTriple
public import TerminalDegreeLateEnergyThinPredictorSemigroup
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.CodegreeMomentAssembly
open scoped Classical Topology BigOperators
noncomputable section

def degreeGateThinMovingBad (N i : ℕ) (G : Graph) : Prop :=
  ∃ u v : Fin N,u≠v ∧
    (bflSignedWeight lateDegreeThinM 1 0 * sharedBFLζ N lateDegreeThinM lateDegreeThinGamma i)*sharedBFLD N i<
      |((allPairWedges (physicalCompleteOffers N) G (canonicalEdge u.val v.val)).card:ℝ)-sharedBFLD N i|

def degreeGateThinStrongPrefix (N r i : ℕ) (G : Graph) : Prop :=
  lateDegreePortableGuard lateDegreeThinEta lateDegreeThinA lateDegreeThinJ N i G ∧
    ¬(degreeGateThinMovingBad N i G ∨
      (JSP960.BookSingleSurvival.IntegerCut.actualCut (1/7) N≤ i ∧ degreeGateTripleLarge N r G))

theorem degree_gate_thin_moving_good_of_stripe (N i : ℕ) (hN : 12≤N) (G : Graph)
    (h : portableBFLBeforeStrips lateDegreeThinEta N lateDegreeThinM lateDegreeThinGamma i G) :
    ¬degreeGateThinMovingBad N i G := by
  rintro ⟨u,v,huv,hBad⟩
  let z : TrackingState := ⟨G,i,fun _=>0,fun _=>0⟩
  have hD := portableBFL_density_ceil (M:=lateDegreeThinM) hN h.1
    (by norm_num [lateDegreeThinEta]) (by norm_num [lateDegreeThinEta])
    (by norm_num [lateDegreeThinEta,lateDegreeThinM])
  have hx : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp : 0<sharedBFLp N i := (Real.rpow_pos_of_pos hx _).trans_le hD
  have hζ := (portableBFL_zeta_bound (M:=lateDegreeThinM) (γ:=lateDegreeThinGamma) hN h.1
    (by norm_num [lateDegreeThinEta]) (by norm_num [lateDegreeThinEta])
    (by norm_num [lateDegreeThinEta,lateDegreeThinM])).1
  have hw := bflRole_actual_pairs_before_exit (by norm_num [lateDegreeThinM] : 3≤lateDegreeThinM)
    (sharedBFLp N) (sharedBFLζ N lateDegreeThinM lateDegreeThinGamma) z u v huv
    (physicalCompleteOffers N) (fun _=>mem_physicalCompleteOffers)
    (fun e he=>(h.2.1.2.2 e he).1) hp hζ h.2.2
  exact (not_lt_of_ge hw) hBad

set_option maxHeartbeats 1600000 in
theorem degree_gate_thin_strong_prefix_base_loss (q : ℝ) (hq : 0≤q) :
    ∃ r : ℕ,∀ᶠ N : ℕ in atTop,
      let T := physicalCompleteOffers N
      let H := JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta N
      let G := physicalCompleteGraph N
      prob (actualRankLaw T) (fun u=>
        actualRankGate T H G (lateDegreePortableGuard lateDegreeThinEta lateDegreeThinA lateDegreeThinJ N) u &&
        !actualRankGate T H G (degreeGateThinStrongPrefix N r) u)≤7*(N:ℝ)^(-q) := by
  obtain ⟨r,hr⟩ := degree_gate_early_triple_unconditional q hq
  refine ⟨r,?_⟩
  filter_upwards [hr,late_degree_thin_actual_stripe_tail q hq,eventually_ge_atTop (12:ℕ)] with N hTriple hMove hN
  intro T H G
  let z := physicalCompleteTrackingState N
  let good := lateDegreePortableGuard lateDegreeThinEta lateDegreeThinA lateDegreeThinJ N
  let stop := fun w : TrackingState=>¬good w.index w.graph
  let c := JSP960.BookSingleSurvival.IntegerCut.actualCut (1/7) N
  let P := fun w : TrackingState=>degreeGateThinMovingBad N w.index w.graph
  let Q := fun w : TrackingState=>c≤w.index ∧ good w.index w.graph ∧ degreeGateTripleLarge N r w.graph
  let B := fun i G=>good i G ∧
    (degreeGateThinMovingBad N i G ∨ (c≤ i ∧ degreeGateTripleLarge N r G))
  have hGuard : (fun i G=>good i G ∧ ¬B i G)=degreeGateThinStrongPrefix N r := by
    funext i G
    apply propext
    unfold B degreeGateThinStrongPrefix good c
    tauto
  have h0 := actual_rank_lost_guard_le_tracking T H G (completeInitial_nodup N) good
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
    refine hMon.trans ?_
    let P' (w : TrackingState) := physicalCompleteStateOK N w ∧ w.index≤H ∧ P w
    have hE : trackingHit T ∅ (fun w=>H≤w.index) P H z =
        trackingHit T ∅ (fun w=>H≤w.index) P' H z := by
      apply trackingHit_congr_on_reached_prefix T ∅ _ _ _ (physicalCompleteStateOK N)
        H H z (physicalCompleteStateOK_start N) (by simp [z,physicalCompleteTrackingState])
      · intro s offer hs ho
        exact physicalCompleteStateOK_next hs (mem_filter.mp ho).2.1
      · intro s hs hi
        simp [P',hs,hi]
    rw [hE]
    refine (trackingHit_mono T ∅ (fun w=>H≤w.index) P' _ ?_ H z).trans hMove
    rintro w ⟨hw,hi,hp⟩ hs
    exact degree_gate_thin_moving_good_of_stripe N w.index hN w.graph
      ((portableBFLBeforeStrips_iff lateDegreeThinEta N lateDegreeThinM lateDegreeThinGamma w).mpr ⟨hi,hw,hs⟩) hp
  have hTriple' : trackingHit T ∅ stop Q H z≤6*(N:ℝ)^(-q) := by
    have hc : c≤H := late_degree_thin_early_triple_horizon N hN
    have hEq := degree_gate_graph_monotone_before_stop_bad_at_cut T ∅ stop (degreeGateTripleLarge N r)
      (fun _ _ h=>degree_gate_triple_large_mono N r _ _ h) c c (H-c) z
      (by simp [z,physicalCompleteTrackingState])
    rw [Nat.sub_add_cancel hc] at hEq
    simp only [stop,not_not] at hEq
    change trackingHit T ∅ stop Q H z=trackingHit T ∅ stop
      (fun w=>w.index=c ∧ good w.index w.graph ∧ degreeGateTripleLarge N r w.graph) c z at hEq
    rw [hEq]
    exact ((trackingHit_mono T ∅ stop _ (fun w=>w.index=c ∧ degreeGateTripleLarge N r w.graph)
      (fun _ h=>⟨h.1,h.2.2⟩) c z).trans
      (t4_trackingHit_stop_mono T ∅ (fun _=>False) stop _ c z (fun _ h=>False.elim h))).trans hTriple
  exact (trackingHit_or T ∅ stop P Q H z).trans
    ((add_le_add hMove' hTriple').trans_eq (by ring))

#print axioms degree_gate_thin_strong_prefix_base_loss
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
