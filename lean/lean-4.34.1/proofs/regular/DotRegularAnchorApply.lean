module

public import DotRegularAssemble
public import RegularPruning
public import RegularPruningCriterion
public import RegularRootInput
@[expose] public section

/-! This file depends on the wider deficit-cap-4 RateWindow proof.
The roots used at the two positive outer anchors are exactly the
same fixed-point equation as the root at the exceptional degree. -/
open Filter Real
open scoped Topology Classical
noncomputable section
namespace Response.Regular.DotOuter

open PairingLimit PairingLimit.Planted

theorem positive_wide_window :
    ∀ᶠ k : ℕ in atTop, ∀ u p, Twin.RateWindow k (u+2) p →
      warningRoot k (u+2) p → Tendsto (cdf (u+2) k) (admissible (u+2)) (𝓝 1) := by
  let δ : ℝ := 1/10^24
  have hd : 0 < δ := by unfold δ; norm_num
  have tiny : 5*δ ≤ 1/10^22 := by unfold δ; norm_num
  have hu : δ ≤ 1/1000000 := by unfold δ; norm_num
  filter_upwards [colourable_of_pruning hd tiny,pruning hd hu,rateWindow_weightScale,
    eventually_ge_atTop (2:ℕ)] with k H cut scale hk
  intro u p win root
  have g := fixed_input_of_warningRoot hk root
  obtain ⟨hp,small⟩ := scale u p win g
  exact H u p win g hp small (cut u p win g)

theorem positive_outer_anchors : PositiveAnchors := by
  filter_upwards [positive_wide_window,anchor_sign] with k H S
  intro d hd hlo hhi
  obtain ⟨p,r,s,lo,hi⟩ := S d hd hlo hhi
  obtain ⟨u,rfl⟩ : ∃ u, d = u+2 := ⟨d-2,by omega⟩
  exact H u p ⟨r.1,s,lo,hi⟩ r

theorem positive_at_locator_wide : PositiveLocator := by
  filter_upwards [positive_wide_window,boundary_certificate,eventually_ge_atTop (3:ℕ)] with k h cert hk
  intro d hd edge sign
  obtain ⟨_,upper,_,err⟩ := (cert d hd).2.2 edge
  obtain ⟨p,r,s⟩ := (show ∃ p, warningRoot k d p ∧ q p k ^ d < Z p k d ^ 2 by
    rw [edge]; exact sign)
  have rate := (rate_sign hk r).1.mp s
  have lower : 1-1700*(log k/k) ≤ deficit k d := by
    linarith only [(abs_le.mp (err p r)).2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) rate.le]
  obtain ⟨u,rfl⟩ : ∃ u, d = u+2 := ⟨d-2,by omega⟩
  exact h u p ⟨r.1,rate,lower,upper.trans (by norm_num)⟩ r

theorem regular_chromatic_of_degree_descent (step : PositiveDownTwo) :
    ∀ᶠ d : ℕ in atTop, Tendsto (mass d (exactAnswer d)) (admissible d) (𝓝 1) :=
  exact_chromatic_of_anchors step positive_outer_anchors positive_at_locator_wide

#print axioms positive_outer_anchors
#print axioms positive_at_locator_wide
#print axioms regular_chromatic_of_degree_descent
end Response.Regular.DotOuter
