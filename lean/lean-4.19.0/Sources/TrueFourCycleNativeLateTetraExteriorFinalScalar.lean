module

public import TrueFourCycleNativeLateTetraExteriorSeries
@[expose] public section

/-! With the common cut taken at the existing epsilon (not
an extra limit), the worst tetra exterior two-length sum is
small enough to absorb every fixed shape overhead. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut Filter
open scoped BigOperators Topology
noncomputable section

set_option maxHeartbeats 5000000 in
theorem eventually_canonical_tetra_exterior_normalized_series (K : ℝ) (hK : 0≤K) :
    ∀ᶠ n : ℕ in atTop,∀ p : ℝ,0≤p → (n:ℝ)*p^2≤2*lowerCommonD n →
    ∀ B S : ℕ,∀ row : ℝ,0≤row → row≤3*lowerCommonD n→1024≤lowerCommonD n→
    let α := paidWindowMass (lowerCommonD n) 1
    K*((n:ℝ)*(∑ b∈Finset.range B,∑ s∈Finset.range S,
      ((n:ℝ)* (27^3*(n:ℝ))^b * (8+(b:ℝ))^43)* p^(9+2*b) *
        (3*row)^s*(336:ℝ)^(b+s)*(α^(b+s-443)/((b+s-443).factorial:ℝ)))) ≤
      (n:ℝ)^(-9/4:ℝ) := by
  let C : ℝ := 3*27^3*336
  have hC : 0≤C := by unfold C; positivity
  have hMargin : (-5:ℝ)/2+sharedCutEta*(5+2*(445:ℝ)+22*C)<(-9:ℝ)/4 := by
    norm_num [C,sharedCutEta]
  filter_upwards [eventually_native_late_chart_scalar_with_slack K C 8 (-9/4) hK hC
    (by norm_num) 41 445 hMargin] with n hLimit
  intro p hp hpD B S row hRow hRow' hD α
  have h := late_tetra_exterior_extra_two_labels_series (Nat.cast_nonneg (α:=ℝ) n) hp hD
    hpD hRow hRow' (by norm_num : (1:ℝ)≤27^3) (by norm_num : (0:ℝ)≤336)
    (by norm_num : (1:ℝ)≤8) B S 43 443
  refine (mul_le_mul_of_nonneg_left h hK).trans ?_
  exact hLimit p hp hpD

end
end JSP960.TrueFourCycle
