module

public import TrueFourCycleIndependentOffShortTrueRootForkClock
public import TrueFourCycleIndependentOffShortActualReleaseEta
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

/-- Original finite root-fork coefficient can use the same all-dial
depth as the other sectors. Restoring the literal one-atom branch
factor can only reduce each nonnegative failure factor. -/
theorem off_short_true_root_fork_actual_uniform_cal (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∃ D : ℕ,
    ∀ G,offShortReleaseGood N i G→∀ (dial : ℝ≥0∞) [Fact (dial≤1)],
      DegreeGatePhysicalRowCal N D G dial (wheelCutDensity N (lowerCommonM₀ N) i) 2 := by
  filter_upwards [off_short_release_actual_all_dial_depth,off_short_release_actual_eta L]
    with N hDepth hEta
  intro i hi
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  have hEq : sharedBFLD N i=h := by
    change sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨D,hD⟩ := hDepth i hi
  have hδ := (hEta i hi).2.1
  rw [hEq] at hD hδ
  refine ⟨D,?_⟩
  intro G hg dial hd
  unfold DegreeGatePhysicalRowCal
  dsimp only
  intro τ hτ j hj e Z hZ t ht
  let T := liveProposals (physicalCompleteOffers N) G
  let K := degreeGateEdgeCatalog T
  let δ := (1+6*(8*degreeGateNormHorizon h/h))*
    Real.exp (degreeGateCavityError h (degreeGateNormHorizon h)
      (1000*((N:ℝ)^offShortReleaseV)^3*offShortReleaseStripe N i)
      (offShortReleaseStripe N i) 2 ((N:ℝ)^offShortReleaseV))-1+offShortReleaseStripe N i
  have hδ' : δ≤1/2 := hδ
  have hQ : 0≤degreeGateModelQ h t := by unfold degreeGateModelQ; positivity
  have hReady := (hD G hg.2.2 hg.1 j hj ⟨τ,hτ⟩ dial).1 e Z hZ t ht
  change |(∏ q∈(K.offers e.val)\Z,
    (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ dial) j e.val q t).toReal))-
      degreeGateModelQ h t|≤δ*degreeGateModelQ h t at hReady
  calc
    _ ≤ ∏ q∈(K.offers e.val)\Z,
      (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ dial) j e.val q t).toReal) := by
      apply Finset.prod_le_prod₀ (fun _ _=>ENNReal.toReal_nonneg)
      intro q _
      let hit := K.gatedRegularHit (degreeGateFixedTypeClock τ dial) j e.val q t
      have hHit : hit≤1 :=
        gated_regular_hit_le_one K (degreeGateFixedTypeClock τ dial) j e.val q t
      rw [degree_gate_gated_branch_regular_factor K τ dial,ENNReal.toReal_mul]
      change (1-(if q=τ then dial else 0) : ℝ≥0∞).toReal * (1-hit).toReal ≤ 1-hit.toReal
      rw [ENNReal.toReal_sub_of_le hHit ENNReal.one_ne_top,ENNReal.toReal_one]
      apply mul_le_of_le_one_left
      · have hReal : hit.toReal≤1 := by
          simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hHit
        exact sub_nonneg.mpr hReal
      · have hf : (1-(if q=τ then dial else 0) : ℝ≥0∞)≤1 := tsub_le_self
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hf
    _ ≤ (1+δ)*degreeGateModelQ h t := by
      have hu := (abs_le.mp hReady).2
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right ((add_le_add_right hδ' 1).trans (by norm_num)) hQ

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
