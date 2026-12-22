module

public import RemovalTerminalLawEarlyTrackingBFLRoleUniformPrefix
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookJointSurvival BookJointSurvival.Timeline
open BookPrivateCavity Filter
open scoped Topology

theorem eventually_bflRole_canonical_moving_pair_prefix
    (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z => sharedBFLH N≤z.index)
        (fun z => ∃ u v : Fin N,u≠v∧
          (bflSignedWeight canonicalBFLM 1 0 * sharedBFLζ N canonicalBFLM canonicalBFLGamma z.index)*sharedBFLD N z.index<
            |((allPairWedges (physicalCompleteOffers N) z.graph
              (canonicalEdge u.val v.val)).card:ℝ)-sharedBFLD N z.index|)
        (sharedBFLH N) (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  filter_upwards [eventually_bflRole_canonical_stripe_tail q hq,
    eventually_ge_atTop (12:ℕ)] with N hTail hN
  let H := sharedBFLH N
  let s := physicalCompleteTrackingState N
  let T := physicalCompleteOffers N
  let S (z : TrackingState) := H≤z.index
  let R := physicalCompleteStateOK N
  let P (z : TrackingState) := ∃ u v : Fin N,u≠v∧
          (bflSignedWeight canonicalBFLM 1 0 * sharedBFLζ N canonicalBFLM canonicalBFLGamma z.index)*sharedBFLD N z.index<
            |((allPairWedges T z.graph (canonicalEdge u.val v.val)).card:ℝ)-sharedBFLD N z.index|
  let Q (z : TrackingState) := R z ∧ z.index≤H ∧ P z
  have hEQ : trackingHit T ∅ S P H s=trackingHit T ∅ S Q H s := by
    apply trackingHit_congr_on_reached_prefix T ∅ S P Q R H H s
      (physicalCompleteStateOK_start N) (by simp [s,physicalCompleteTrackingState])
    · intro z t hz ht
      exact physicalCompleteStateOK_next hz (Finset.mem_filter.mp ht).2.1
    · intro z hz hi
      exact ⟨fun h => ⟨hz,hi,h⟩,fun h => h.2.2⟩
  have hSafe (z : TrackingState) (hz : R z) (hi : z.index≤H)
      (hStrip : sharedBFLStripe N canonicalBFLM canonicalBFLGamma z)
      (u v : Fin N) (huv : u≠v) :
      |((allPairWedges T z.graph (canonicalEdge u.val v.val)).card:ℝ)-sharedBFLD N z.index| ≤
        (bflSignedWeight canonicalBFLM 1 0 * sharedBFLζ N canonicalBFLM canonicalBFLGamma z.index)*sharedBFLD N z.index := by
    have hM : 3≤canonicalBFLM := by norm_num [canonicalBFLM]
    have hMcut : 1/(canonicalBFLM:ℝ)≤1/10000000000 := by norm_num [canonicalBFLM]
    have hp := sharedBFL_density_ceil (M:=canonicalBFLM) hN hi hMcut
    have hp' : 0<sharedBFLp N z.index :=
      (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le hp
    obtain ⟨hζ,_⟩ := sharedBFL_zeta_bound (γ:=canonicalBFLGamma) hN hi hMcut
    have h := bflRole_actual_pairs_before_exit hM (sharedBFLp N) (sharedBFLζ N canonicalBFLM canonicalBFLGamma)
      z u v huv T (fun _ => mem_physicalCompleteOffers) (fun e he => (hz.2.2 e he).1) hp' hζ hStrip
    unfold sharedBFLD
    exact h
  change trackingHit T ∅ S P H s≤_
  rw [hEQ]
  refine (trackingHit_mono T ∅ S Q _ ?_ H s).trans hTail
  intro z hQ hStrip
  obtain ⟨hz,hi,hP⟩ := hQ
  have hNoP : ¬P z := by
    simp only [P, not_exists, not_and]
    intro u v huv
    exact not_lt_of_ge (hSafe z hz hi hStrip u v huv)
  exact hNoP hP










end JSP960.RemovalTerminalLaw
