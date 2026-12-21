module

public import BookPrivateCavityBFLActualAuxAll
public import BookJointSurvivalPhysicalStripeTransfer
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess
open JSP960.BookJointSurvival.Timeline
open scoped Topology

def sharedBFLStripe (N M : ℕ) (γ : ℝ) (z : TrackingState) : Prop :=
  ∀ j∈bflStripCatalogue N M,
    bflPhysicalStripScore N M (sharedBFLp N) (sharedBFLζ N M γ) j z<1

theorem sharedBFLBeforeStrips_iff (N M : ℕ) (γ : ℝ) (z : TrackingState) :
    sharedBFLBeforeStrips N M γ z.index z.graph ↔
      z.index≤sharedBFLH N ∧ physicalCompleteStateOK N z ∧ sharedBFLStripe N M γ z := by
  cases z
  rfl

theorem eventually_sharedBFL_liveRow_defect (M : ℕ) (hM : 3≤M)
    (hMcut : 1/(M:ℝ)≤1/10000000000) (γ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z : TrackingState,
      physicalCompleteStateOK n z → z.index ≤ lowerCommonSteps n → sharedBFLStripe n M γ z →
      ∀ e ∈ z.graph.toFinset,
        |((edgeHitChoices (liveProposals (physicalCompleteOffers n) z.graph) e).card:ℝ) -
          wheelCutDensity n (lowerCommonM₀ n) z.index| ≤
          bflSignedWeight M 1 0*(n:ℝ)^(-γ)*wheelCutDensity n (lowerCommonM₀ n) z.index := by
  filter_upwards [eventually_ge_atTop (12:ℕ)] with n hn z hz hi hStrip e he
  have hg := (sharedBFLBeforeStrips_iff n M γ z).mpr ⟨hi,hz,hStrip⟩
  have hRows := (sharedBFL_state_live hn hM hMcut hg).2.2.2.2 e (List.mem_toFinset.mp he)
  have hD : sharedBFLD n z.index=wheelCutDensity n (lowerCommonM₀ n) z.index := by
    rw [lowerCommonM₀_matches_completeMass, wheel_completeMass_choose]
    rfl
  rw [←incidence_eq_edgeHitChoices,incidence_live_eq_tracking,←hD]
  exact hRows.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sharedBFL_zeta_bound (γ:=γ) hn hi hMcut).2
      (show 0≤bflSignedWeight M 1 0 by unfold bflSignedWeight; positivity))
    (show 0≤sharedBFLD n z.index by unfold sharedBFLD; positivity))

theorem actual_live_rows_tendsto_from_sharedBFL {a γ : ℝ} (haγ : a<γ)
    (M : ℕ) (hM : 3≤M) (hMcut : 1/(M:ℝ)≤1/10000000000)
    (hFail : Tendsto (fun n =>
      trackingHit (physicalCompleteOffers n) ∅
        (fun z => lowerCommonSteps n ≤ z.index)
        (fun z => ¬sharedBFLStripe n M γ z) (lowerCommonSteps n) (physicalCompleteTrackingState n)) atTop (𝓝 0)) :
    Tendsto (fun n => trackingHit (physicalCompleteOffers n) ∅
      (fun z => lowerCommonSteps n ≤ z.index)
      (fun z => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) z.index z.graph)
      (lowerCommonSteps n) (physicalCompleteTrackingState n)) atTop (𝓝 0) :=
  actual_live_rows_tendsto_from_stripe haγ (fun n z => sharedBFLStripe n M γ z)
    (eventually_sharedBFL_liveRow_defect M hM hMcut γ) hFail

end JSP960.BookPrivateCavity

