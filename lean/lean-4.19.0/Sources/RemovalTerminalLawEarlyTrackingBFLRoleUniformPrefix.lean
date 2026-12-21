module

public import RemovalTerminalLawEarlyTrackingBFLRoleMaximum
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookJointSurvival BookJointSurvival.Timeline
open BookPrivateCavity Filter
open scoped Topology

theorem eventually_bflRole_canonical_stripe_tail (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z => sharedBFLH N≤z.index)
        (fun z => ¬sharedBFLStripe N canonicalBFLM canonicalBFLGamma z)
        (sharedBFLH N) (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  apply eventually_sharedBFL_unconditional_from_physical canonicalBFLM
    (γ':=canonicalBFLGamma') (bPow:=canonicalBFLTilt) (q:=q)
    (a:=canonicalBFLError) (η:=canonicalBFLError) (ηD:=canonicalBFLError) (ηS:=canonicalBFLError)
    (ε:=canonicalBFLPin)
  all_goals first
    | exact hq
    | exact eventually_bflRole_canonical_physical_drift
    | norm_num [canonicalBFLM,canonicalBFLGamma,canonicalBFLGamma',canonicalBFLError,
        canonicalBFLPin,canonicalBFLTilt]

/-- True all-pair codegrees remain in a common relative corridor all
the way to the exact integer thin cutoff. This includes a pair whose
connecting edge has already been deleted. -/
theorem eventually_bflRole_canonical_all_pair_prefix
    (a q : ℝ) (ha : a<canonicalBFLGamma) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z => sharedBFLH N≤z.index)
        (fun z => ∃ u v : Fin N,u≠v∧
          (N:ℝ)^(-a)*sharedBFLD N z.index<
            |((allPairWedges (physicalCompleteOffers N) z.graph
              (canonicalEdge u.val v.val)).card:ℝ)-sharedBFLD N z.index|)
        (sharedBFLH N) (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  let C := bflSignedWeight canonicalBFLM 1 0
  have hC := eventual_const_rpow_absorption (c:=C) (a:=(-canonicalBFLGamma)) (b:=(-a)) (by linarith only [ha])
  filter_upwards [eventually_bflRole_canonical_stripe_tail q hq,hC,
    eventually_ge_atTop (12:ℕ)] with N hTail hc hN
  let H := sharedBFLH N
  let s := physicalCompleteTrackingState N
  let T := physicalCompleteOffers N
  let S (z : TrackingState) := H≤z.index
  let R := physicalCompleteStateOK N
  let P (z : TrackingState) := ∃ u v : Fin N,u≠v∧
          (N:ℝ)^(-a)*sharedBFLD N z.index<
            |((allPairWedges T z.graph (canonicalEdge u.val v.val)).card:ℝ)-sharedBFLD N z.index|
  let Q (z : TrackingState) := R z ∧ z.index≤H ∧ P z
  have hEQ : trackingHit T ∅ S P H s=trackingHit T ∅ S Q H s := by
    apply trackingHit_congr_on_reached_prefix T ∅ S P Q R H H s
      (physicalCompleteStateOK_start N) (by simp [s,physicalCompleteTrackingState])
    · intro z t hz ht
      exact physicalCompleteStateOK_next hz (Finset.mem_filter.mp ht).2.1
    · intro z hz hi
      exact ⟨fun h => ⟨hz,hi,h⟩,fun h => h.2.2⟩
  change trackingHit T ∅ S P H s≤_
  rw [hEQ]
  refine (trackingHit_mono T ∅ S Q _ ?_ H s).trans hTail
  rintro z ⟨hz,hi,u,v,huv,hbad⟩ hStrip
  have hM : 3≤canonicalBFLM := by norm_num [canonicalBFLM]
  have hMcut : 1/(canonicalBFLM:ℝ)≤1/10000000000 := by norm_num [canonicalBFLM]
  have hp := sharedBFL_density_ceil (M:=canonicalBFLM) hN hi hMcut
  have hp' : 0<sharedBFLp N z.index :=
    (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le hp
  obtain ⟨hζ,hζU⟩ := sharedBFL_zeta_bound (γ:=canonicalBFLGamma) hN hi hMcut
  have h := bflRole_actual_pairs_before_exit hM (sharedBFLp N) (sharedBFLζ N canonicalBFLM canonicalBFLGamma)
    z u v huv T (fun _ => mem_physicalCompleteOffers) (fun e he => (hz.2.2 e he).1) hp' hζ hStrip
  have hD : 0≤sharedBFLD N z.index := by unfold sharedBFLD; positivity
  have hC0 : 0≤C := by unfold C bflSignedWeight; positivity
  have hU := (mul_le_mul_of_nonneg_left hζU hC0).trans hc
  exact (not_lt_of_ge (h.trans (mul_le_mul_of_nonneg_right hU hD))) hbad

end JSP960.RemovalTerminalLaw
