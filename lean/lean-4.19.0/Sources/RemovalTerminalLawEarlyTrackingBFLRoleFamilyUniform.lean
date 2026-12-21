module

public import RemovalTerminalLawEarlyTrackingBFLRoleFamilyEventually
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity
open scoped BigOperators
open Filter

def BFLShapeTailAt (M : ℕ) (γ ε k : ℝ) (N : ℕ)
    (w : List LadderLetter) (σ : Bool) : Prop :=
  ∀ (a b : Fin N) (m₀ δ : ℝ) (T : Finset Offer) (stop : TrackingState→Prop)
    (x : TrackingState) (n : ℕ),
    0≤δ → δ≤1/2 → n≤N^2 → 0<m₀-3*(n:ℝ) → (N:ℝ)≤m₀-3*(n:ℝ) →
    Real.log m₀-Real.log (m₀-3*(n:ℝ))≤Real.log N →
    (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤bflNoiseDensity m₀ n →
    BFLFamilyOneHypotheses M γ ε m₀ δ T stop x n w σ a b →
    trackingHit T ∅ (fun z => stop z ∨ n≤z.index)
      (fun z => z.index≤n ∧ 1≤bflPhysicalStripScore N M (bflNoiseDensity m₀)
        (bflNoiseZeta N M γ m₀) (w,(a,b),σ) z) n x ≤ (N:ℝ)^(-k)

theorem bflEventually_all_shapes (M : ℕ) (hM : 3≤M) (γ ε bPow k : ℝ)
    (hε : 0≤ε) (hγ : 0≤γ) (hbPow : 0<bPow) (hSlack : bPow<2/(M:ℝ)-ε-2*γ) (hk : 0≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ w∈bflTrackedWords M,∀ σ : Bool,BFLShapeTailAt M γ ε k N w σ := by
  rw [Filter.eventually_all_finset]
  intro w hw
  rw [Filter.eventually_all]
  intro σ
  obtain ⟨hW,hne⟩ := (mem_bflTrackedWords M hM w).mp hw
  exact bflEventual_one_shape M γ ε bPow k hε hγ hbPow hSlack hk w σ hW hne

theorem bflCatalogue_mem_word {N M : ℕ} (j : List LadderLetter×(Fin N×Fin N)×Bool)
    (hj : j∈bflStripCatalogue N M) : j.1∈bflTrackedWords M := by
  classical
  unfold bflStripCatalogue at hj
  exact (Finset.mem_product.mp (Finset.mem_filter.mp hj).1).1

theorem bflEventually_family_hit (M : ℕ) (hM : 3≤M) (γ ε bPow k : ℝ)
    (hε : 0≤ε) (hγ : 0≤γ) (hbPow : 0<bPow) (hSlack : bPow<2/(M:ℝ)-ε-2*γ) (hk : 0≤k) :
    ∀ᶠ N : ℕ in atTop,∀ (m₀ δ : ℝ) (T : Finset Offer) (stop : TrackingState→Prop)
      (x : TrackingState) (n : ℕ), 0≤δ → δ≤1/2 → n≤N^2 → 0<m₀-3*(n:ℝ) →
      (N:ℝ)≤m₀-3*(n:ℝ) → Real.log m₀-Real.log (m₀-3*(n:ℝ))≤Real.log N →
      (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤bflNoiseDensity m₀ n →
      (∀ j∈bflStripCatalogue N M,
        BFLFamilyOneHypotheses M γ ε m₀ δ T stop x n j.1 j.2.2 j.2.1.1 j.2.1.2) →
      trackingHit T ∅ (fun z => stop z ∨ n≤z.index)
        (fun z => ∃ j∈bflStripCatalogue N M,z.index≤n ∧
          1≤bflPhysicalStripScore N M (bflNoiseDensity m₀) (bflNoiseZeta N M γ m₀) j z) n x
       ≤ (((bflTrackedWords M).card*(N*N*2):ℕ):ℝ)*(N:ℝ)^(-k) := by
  filter_upwards [bflEventually_all_shapes M hM γ ε bPow k hε hγ hbPow hSlack hk] with N hAll
  intro m₀ δ T stop x n hδ hδ' hn hmass hN hlog hcut hHyp
  apply bflPhysical_family_exit N M (bflNoiseDensity m₀) (bflNoiseZeta N M γ m₀) T stop n x
    ((N:ℝ)^(-k)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  intro j hj
  have H := hAll j.1 (bflCatalogue_mem_word j hj) j.2.2
    j.2.1.1 j.2.1.2 m₀ δ T stop x n hδ hδ' hn hmass hN hlog hcut (hHyp j hj)
  exact H

end JSP960.RemovalTerminalLaw
