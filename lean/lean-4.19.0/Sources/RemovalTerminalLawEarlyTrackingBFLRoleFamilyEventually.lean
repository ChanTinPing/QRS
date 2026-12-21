module

public import RemovalTerminalLawEarlyTrackingBFLRoleNoiseAdapter
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity
open scoped BigOperators
open Filter

noncomputable def bflPhysicalStripLow (M : ℕ) (w : List LadderLetter) : ℝ :=
  (1-1/(4*((bflWordState w).edges.card:ℝ)))*bflSignedWeight M w.length (escapeCount w)

theorem bflPhysicalStripLow_lt (M : ℕ) (w : List LadderLetter)
    (hw : BFLBoundedWord M w) (hne : w≠[]) :
    bflPhysicalStripLow M w < bflSignedWeight M w.length (escapeCount w) := by
  obtain ⟨s,hs⟩ := ladderWordAllowed_constructor w hw.1
  have hC := (ladder_count_exponents s w hs).2
  change s.edges.card+escapeCount w=2*w.length at hC
  have hE : escapeCount w≤w.length := List.length_filter_le _ _
  have hL : 0<w.length := List.length_pos_iff.mpr hne
  have hPos : (0:ℝ)<(s.edges.card:ℝ) := by exact_mod_cast (show 0<s.edges.card by omega)
  have hW : 0<bflSignedWeight M w.length (escapeCount w) := by unfold bflSignedWeight; positivity
  unfold bflPhysicalStripLow
  rw [bflWordState_of_actual w s hs]
  refine mul_lt_of_lt_one_left hW ?_
  have H : 0<1/(4*(s.edges.card:ℝ)) := by positivity
  linarith only [H]

noncomputable def bflOrientedRawScore {N : ℕ} (M : ℕ) (γ m₀ : ℝ)
    (w : List LadderLetter) (σ : Bool) (a b : Fin N) : TrackingState→ℝ :=
  bflNoiseScore (bflWordState (bflSignedLadderLeft w σ))
    (bflWordState (bflSignedLadderRight w σ))
    (bflWordState_good (bflSignedLadderLeft w σ))
    (bflWordState_good (bflSignedLadderRight w σ)) a b M γ m₀

structure BFLFamilyOneHypotheses {N : ℕ} (M : ℕ) (γ ε m₀ δ : ℝ)
    (T : Finset Offer) (stop : TrackingState→Prop) (x : TrackingState) (n : ℕ)
    (w : List LadderLetter) (σ : Bool) (a b : Fin N) : Prop where
  sizeL : 6*(((bflWordState (bflSignedLadderLeft w σ)).edges.card+1:ℕ):ℝ)≤m₀-3*(n:ℝ)
  sizeR : 6*(((bflWordState (bflSignedLadderRight w σ)).edges.card+1:ℕ):ℝ)≤m₀-3*(n:ℝ)
  initial : bflOrientedRawScore M γ m₀ w σ a b x<bflPhysicalStripLow M w
  physical : ∀ z : TrackingState, ¬stop z → z.index<n →
    BFLNoisePhysicalGuard (bflWordState (bflSignedLadderLeft w σ))
      (bflWordState (bflSignedLadderRight w σ))
      (bflWordState_good (bflSignedLadderLeft w σ))
      (bflWordState_good (bflSignedLadderRight w σ)) a b m₀ δ ε T z
  drift : ∀ z : TrackingState, ¬stop z → z.index<n →
    bflPhysicalStripLow M w≤bflOrientedRawScore M γ m₀ w σ a b z →
    bflOrientedRawScore M γ m₀ w σ a b z<bflSignedWeight M w.length (escapeCount w) →
    (ordinaryChoices T z.graph ∅).Nonempty →
    (∑ u∈ordinaryChoices T z.graph ∅,(bflOrientedRawScore M γ m₀ w σ a b (trackingNext T ∅ z u)-
        bflOrientedRawScore M γ m₀ w σ a b z))/((ordinaryChoices T z.graph ∅).card:ℝ)≤0

theorem bflEventual_one_shape (M : ℕ) (γ ε bPow k : ℝ) (hε : 0≤ε) (hγ : 0≤γ)
    (hbPow : 0<bPow) (hSlack : bPow<2/(M:ℝ)-ε-2*γ) (hk : 0≤k)
    (w : List LadderLetter) (σ : Bool) (hw : BFLBoundedWord M w) (hne : w≠[]) :
    ∀ᶠ N : ℕ in atTop,∀ (a b : Fin N) (m₀ δ : ℝ) (T : Finset Offer)
      (stop : TrackingState→Prop) (x : TrackingState) (n : ℕ),
      0≤δ → δ≤1/2 → n≤N^2 → 0<m₀-3*(n:ℝ) → (N:ℝ)≤m₀-3*(n:ℝ) →
      Real.log m₀-Real.log (m₀-3*(n:ℝ))≤Real.log N →
      (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤bflNoiseDensity m₀ n →
      BFLFamilyOneHypotheses M γ ε m₀ δ T stop x n w σ a b →
      trackingHit T ∅ (fun z => stop z ∨ n≤z.index)
        (fun z => z.index≤n ∧ 1≤bflPhysicalStripScore N M (bflNoiseDensity m₀)
          (bflNoiseZeta N M γ m₀) (w,(a,b),σ) z) n x ≤ (N:ℝ)^(-k) := by
  let l := bflSignedLadderLeft w σ
  let r := bflSignedLadderRight w σ
  filter_upwards [eventually_bflNoise_actual_critical_strip
    (bflWordState l) (bflWordState r) (bflWordState_good l) (bflWordState_good r)
    (bflWordState_no_root_edge l) (bflWordState_no_root_edge r)
    M γ ε (bflPhysicalStripLow M w) (bflSignedWeight M w.length (escapeCount w)) bPow k hε hγ
    (bflPhysicalStripLow_lt M w hw hne) hbPow hSlack hk] with N H
  intro a b m₀ δ T stop x n hδ hδ1 hn hm hN hlog hcut G
  have H' := H a b m₀ δ T stop x n hδ hδ1 hn hm hN G.sizeL G.sizeR hlog hcut G.initial G.physical G.drift
  refine (trackingHit_mono T ∅ _ _ _ ?_ n x).trans H'
  intro z hz
  have hm₀ : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hzn : (z.index:ℝ)≤(n:ℝ) := by exact_mod_cast hz.1
  have hp : 0<bflNoiseDensity m₀ z.index := div_pos (by linarith only [hm,hzn]) hm₀
  have Hscore := bflPhysicalStripScore_noise_eq N M γ m₀ w a b σ z hp
  refine ⟨hz.1,?_⟩
  dsimp only at Hscore
  rw [Hscore]
  exact le_mul_of_one_le_right (by unfold bflSignedWeight; positivity) hz.2

end JSP960.RemovalTerminalLaw
