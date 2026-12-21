module

public import BookPrivateCavityBFLStripeTransfer
public import RemovalTerminalLawEarlyTrackingBFLRoleCompetingStops
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Topology

theorem trackingHit_stop_congr_until_cut (T : Finset Offer) (F : Finset Edge)
    (stop stop' P R : TrackingState → Prop) (H d : ℕ) (s : TrackingState)
    (hR : R s) (hTime : s.index+d≤H)
    (hNext : ∀ z v, R z → v∈ordinaryChoices T z.graph F → R (trackingNext T F z v))
    (hStop : ∀ z, R z → z.index<H → (stop z ↔ stop' z)) :
    trackingHit T F stop P d s = trackingHit T F stop' P d s := by
  classical
  induction d generalizing s with
  | zero => simp only [trackingHit_zero]
  | succ d ih =>
    by_cases hp : P s
    · rw [trackingHit_now T F stop _ _ _ hp,trackingHit_now T F stop' _ _ _ hp]
    have hh := hStop s hR (by omega)
    by_cases hS : stop s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · rw [trackingHit_stop T F stop _ _ _ hp hS,
        trackingHit_stop T F stop' _ _ _ hp (by tauto)]
    · have hGo : (ordinaryChoices T s.graph F).Nonempty := by tauto
      rw [trackingHit_go T F stop _ _ _ hp (by tauto) hGo,
        trackingHit_go T F stop' _ _ _ hp (by tauto) hGo]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      apply ih _ (hNext s a hR ha)
      change s.index+1+d≤H
      omega

theorem sharedBFL_aux_stop_congr (N M : ℕ) (γ : ℝ) (P : TrackingState→Prop) :
    trackingHit (physicalCompleteOffers N) ∅
      (fun z => sharedBFLH N≤z.index ∨ ¬sharedBFLStripe N M γ z)
      P (sharedBFLH N) (physicalCompleteTrackingState N) =
    trackingHit (physicalCompleteOffers N) ∅
      (fun z => ¬sharedBFLBeforeStrips N M γ z.index z.graph)
      P (sharedBFLH N) (physicalCompleteTrackingState N) := by
  apply trackingHit_stop_congr_until_cut _ ∅ _ _ _ (physicalCompleteStateOK N)
    (sharedBFLH N) (sharedBFLH N) _
    (physicalCompleteStateOK_start N) (by simp [physicalCompleteTrackingState])
  · intro z a hz ha
    exact physicalCompleteStateOK_next hz (Finset.mem_filter.mp ha).2.1
  · intro z hz hi
    rw [sharedBFLBeforeStrips_iff]
    have hT : ¬sharedBFLH N≤z.index := by omega
    simp only [hi.le,hz,hT,false_or,true_and]

theorem eventually_sharedBFL_stripe_failure_from_conditional
    (M : ℕ) (hM : 3≤M) (hMcut : 1/(M:ℝ)≤1/10000000000)
    {γ γ' a η ηD ηS ε : ℝ} (hΓ : γ'<γ) (ha : 0<a) (haγ : a<γ)
    (haM : a+γ<2/(M:ℝ)) (hη : 0<η) (hηγ' : η<γ')
    (hηM : η<1/(12*(M:ℝ))) (hηD : 0<ηD) (hηD' : ηD<γ') (hηD4 : ηD<1/4)
    (hηS : 0<ηS) (hηS' : ηS<γ') (hηSM : ηS<1/(2*(M:ℝ))) (hε : 0<ε)
    (q : ℝ) (hq : 0≤q)
    (hSigned : ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅
        (fun z => sharedBFLH N≤z.index ∨
          sharedBFLAllAuxBad N M γ a η ηD ηS ε z ∨ ¬physicalCompleteStateOK N z)
        (fun z => ¬sharedBFLStripe N M γ z) (sharedBFLH N) (physicalCompleteTrackingState N) ≤
          (N:ℝ)^(-(q+1))) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z => sharedBFLH N≤z.index)
        (fun z => ¬sharedBFLStripe N M γ z) (sharedBFLH N) (physicalCompleteTrackingState N) ≤
          (N:ℝ)^(-q) := by
  have hA := eventually_sharedBFL_allAux_before_strips M hM hMcut hΓ ha haγ haM
    hη hηγ' hηM hηD hηD' hηD4 hηS hηS' hηSM hε (q+1) (by positivity)
  filter_upwards [hA,hSigned,eventually_ge_atTop (2:ℕ)] with N hAN hSN hN
  let T := physicalCompleteOffers N
  let s := physicalCompleteTrackingState N
  let H := sharedBFLH N
  let P (z : TrackingState) := ¬sharedBFLStripe N M γ z
  let Q := sharedBFLAllAuxBad N M γ a η ηD ηS ε
  let G (z : TrackingState) := H≤z.index
  have hT := trackingHit_competing_guards T ∅ G P Q H s
  have hPN : trackingHit T ∅ (fun z => G z ∨ Q z) P H s ≤ (N:ℝ)^(-(q+1)) := by
    rw [←physicalComplete_trackingHit_add_sound_stop (fun z => G z ∨ Q z) P H s
      (physicalCompleteStateOK_start N)]
    have he : (fun z => (G z ∨ Q z) ∨ ¬physicalCompleteStateOK N z) =
        (fun z => G z ∨ Q z ∨ ¬physicalCompleteStateOK N z) := by
      funext z
      exact propext or_assoc
    rw [he]
    exact hSN
  have hQN : trackingHit T ∅ (fun z => G z ∨ P z) Q H s ≤ (N:ℝ)^(-(q+1)) := by
    rw [sharedBFL_aux_stop_congr N M γ Q]
    exact hAN
  refine (trackingHit_mono T ∅ G P (fun z => P z ∨ Q z) (fun _ => Or.inl) H s).trans
    (hT.trans ((add_le_add hPN hQN).trans ?_))
  have hx2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hx : (0:ℝ)<N := by linarith
  rw [show -(q+1)= -q + -1 by ring,Real.rpow_add hx,Real.rpow_neg_one]
  rw [show (N:ℝ)^(-q)*(N:ℝ)⁻¹+(N:ℝ)^(-q)*(N:ℝ)⁻¹=(2*(N:ℝ)⁻¹)*(N:ℝ)^(-q) by ring]
  refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans_eq (one_mul _)
  rw [←div_eq_mul_inv]
  exact (div_le_one hx).mpr hx2

theorem sharedBFL_stripe_tendsto_of_eventual_tail {M : ℕ} {γ q : ℝ}
    (hq : 0<q)
    (hTail : ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z => sharedBFLH N≤z.index)
        (fun z => ¬sharedBFLStripe N M γ z) (sharedBFLH N) (physicalCompleteTrackingState N) ≤
          (N:ℝ)^(-q)) :
    Tendsto (fun N =>
      trackingHit (physicalCompleteOffers N) ∅ (fun z => sharedBFLH N≤z.index)
        (fun z => ¬sharedBFLStripe N M γ z) (sharedBFLH N) (physicalCompleteTrackingState N))
        atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop)
  · exact Eventually.of_forall (fun _ => trackingHit_nonneg _ ∅ _ _ _ _)
  · exact hTail

end JSP960.BookPrivateCavity

