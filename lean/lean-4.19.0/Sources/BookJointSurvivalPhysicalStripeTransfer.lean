module

public import BookJointSurvivalPhysicalAggregateEndpoint
@[expose] public section

/-! The only remaining BFL-to-maximum interface: convert a uniform
row error C n^-gamma on its common moving stripe to the canonical
exact-index guard. The true state frame and endpoint are preserved. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity Filter
open scoped Topology
noncomputable section

theorem trackingHit_congr_on_reached_prefix (T : Finset Offer) (F : Finset Edge)
    (stop P Q R : TrackingState → Prop) (H d : ℕ) (s : TrackingState)
    (hR : R s) (hTime : s.index+d ≤ H)
    (hNext : ∀ z v, R z → v ∈ ordinaryChoices T z.graph F → R (trackingNext T F z v))
    (hPQ : ∀ z, R z → z.index ≤ H → (P z ↔ Q z)) :
    trackingHit T F stop P d s = trackingHit T F stop Q d s := by
  classical
  induction d generalizing s with
  | zero =>
    rw [trackingHit_zero,trackingHit_zero]
    simp only [trackingBit,hPQ s hR (by omega)]
  | succ d ih =>
    have hSame := hPQ s hR (by omega)
    by_cases h : P s
    · rw [trackingHit_now T F stop P _ _ h,trackingHit_now T F stop Q _ _ (hSame.mp h)]
    have h' : ¬Q s := fun hq => h (hSame.mpr hq)
    by_cases hx : stop s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · rw [trackingHit_stop T F stop P _ _ h hx,trackingHit_stop T F stop Q _ _ h' hx]
    push Not at hx
    rw [trackingHit_go T F stop P d s h hx.1 hx.2,
        trackingHit_go T F stop Q d s h' hx.1 hx.2]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    apply ih _ (hNext s t hR ht)
    change s.index+1+d ≤ H
    omega

theorem eventual_physical_rows_from_stripe {a γ C : ℝ} (haγ : a < γ)
    (stripe : ℕ → TrackingState → Prop)
    (hStripe : ∀ᶠ n : ℕ in atTop, ∀ z : TrackingState,
      physicalCompleteStateOK n z → z.index ≤ lowerCommonSteps n → stripe n z →
      ∀ e ∈ z.graph.toFinset,
        |((edgeHitChoices (liveProposals (physicalCompleteOffers n) z.graph) e).card:ℝ) -
          wheelCutDensity n (lowerCommonM₀ n) z.index| ≤
          C*(n:ℝ)^(-γ)*wheelCutDensity n (lowerCommonM₀ n) z.index) :
    ∀ᶠ n : ℕ in atTop,
      trackingHit (physicalCompleteOffers n) ∅
        (fun z => lowerCommonSteps n ≤ z.index)
        (fun z => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) z.index z.graph)
        (lowerCommonSteps n) (physicalCompleteTrackingState n) ≤
      trackingHit (physicalCompleteOffers n) ∅
        (fun z => lowerCommonSteps n ≤ z.index)
        (fun z => ¬stripe n z) (lowerCommonSteps n) (physicalCompleteTrackingState n) := by
  have hC := eventual_const_rpow_absorption (c:=C) (a:=(-γ)) (b:=(-a)) (by linarith)
  filter_upwards [hStripe,hC] with n hs hc
  let H := lowerCommonSteps n
  let s := physicalCompleteTrackingState n
  let T := physicalCompleteOffers n
  let R := physicalCompleteStateOK n
  let P := fun z : TrackingState => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) z.index z.graph
  let Q := fun z : TrackingState => R z ∧ z.index ≤ H ∧ P z
  let S := fun z : TrackingState => H ≤ z.index
  have hx : trackingHit T ∅ S P H s = trackingHit T ∅ S Q H s := by
    apply trackingHit_congr_on_reached_prefix T ∅ S P Q R H H s (physicalCompleteStateOK_start n)
      (by simp [s,physicalCompleteTrackingState])
    · intro z v hz hv
      exact physicalCompleteStateOK_next hz (Finset.mem_filter.mp hv).2.1
    · intro z hz hi
      exact ⟨fun h => ⟨hz,hi,h⟩,fun h => h.2.2⟩
  rw [hx]
  apply trackingHit_mono
  intro z hz h
  apply hz.2.2
  refine ⟨hz.2.1,hz.1,?_⟩
  intro e he
  have h0 : 0 ≤ wheelCutDensity n (lowerCommonM₀ n) z.index := by
    unfold wheelCutDensity
    positivity
  exact (hs z hz.1 hz.2.1 h e he).trans (mul_le_mul_of_nonneg_right hc h0)

theorem actual_live_rows_tendsto_from_stripe {a γ C : ℝ} (haγ : a < γ)
    (stripe : ℕ → TrackingState → Prop)
    (hStripe : ∀ᶠ n : ℕ in atTop, ∀ z : TrackingState,
      physicalCompleteStateOK n z → z.index ≤ lowerCommonSteps n → stripe n z →
      ∀ e ∈ z.graph.toFinset,
        |((edgeHitChoices (liveProposals (physicalCompleteOffers n) z.graph) e).card:ℝ) -
          wheelCutDensity n (lowerCommonM₀ n) z.index| ≤
          C*(n:ℝ)^(-γ)*wheelCutDensity n (lowerCommonM₀ n) z.index)
    (hFail : Tendsto (fun n =>
      trackingHit (physicalCompleteOffers n) ∅
        (fun z => lowerCommonSteps n ≤ z.index)
        (fun z => ¬stripe n z) (lowerCommonSteps n) (physicalCompleteTrackingState n)) atTop (𝓝 0)) :
    Tendsto (fun n => trackingHit (physicalCompleteOffers n) ∅
      (fun z => lowerCommonSteps n ≤ z.index)
      (fun z => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) z.index z.graph)
      (lowerCommonSteps n) (physicalCompleteTrackingState n)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hFail
  · exact Eventually.of_forall (fun n => trackingHit_nonneg _ ∅ _ _ _ _)
  · exact eventual_physical_rows_from_stripe haγ stripe hStripe

end
end JSP960.BookJointSurvival.Timeline
