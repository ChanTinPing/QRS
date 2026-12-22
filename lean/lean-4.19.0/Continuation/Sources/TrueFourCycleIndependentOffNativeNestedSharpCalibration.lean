module

public import TrueFourCycleIndependentOffNativeNestedLeftImageMean
public import TrueFourCycleIndependentOffShortActualReleaseEta
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def offNativeNestedCalibration (N i : ℕ) : ℝ :=
  let h := sharedBFLD N i
  let S := degreeGateNormHorizon h
  let ζ := offShortReleaseStripe N i
  let X := (N:ℝ)^offShortReleaseV
  (1+6*(8*S/h))*Real.exp (degreeGateCavityError h S (1000*X^3*ζ) ζ 2 X)+ζ

/-- Same actual all-dial private row calibration, retaining the
near-one factor needed for a logarithmically growing birth roster. -/
theorem off_native_nested_actual_sharp_all_dial (_L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∃ D : ℕ,
    ∀ G,offShortReleaseGood N i G→∀ (dial : ℝ≥0∞) [Fact (dial≤1)],
      DegreeGatePhysicalRowCal N D G dial (wheelCutDensity N (lowerCommonM₀ N) i)
        (offNativeNestedCalibration N i) := by
  filter_upwards [off_short_release_actual_all_dial_depth] with N hDepth
  intro i hi
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  have hEq : sharedBFLD N i=h := by
    change sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨D,hD⟩ := hDepth i hi
  rw [hEq] at hD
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
    _ = _ := by
      unfold offNativeNestedCalibration
      rw [hEq]
      dsimp only [δ]
      ring

/-- The true finite relative calibration is paid uniformly before
the host, root, dial, or marked length is selected. -/
theorem off_native_nested_actual_sharp_power (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
    0≤offNativeNestedCalibration N i ∧ ∀ u≤offShortReleaseCutoff L N+1,
      offNativeNestedCalibration N i^(1+2*u)≤2 := by
  have hv : 0<offShortReleaseV := off_short_release_exponents.1
  have hv5 : 5*offShortReleaseV<offDeepGamma := by
    norm_num [offShortReleaseV,offDeepEta,offDeepGamma,offDeepM]
  filter_upwards [off_short_release_actual_eta L,off_fresh_short_deep_gradient_parameters hv hv5]
    with N hEta hNum
  intro i hi
  let h := sharedBFLD N i
  let S := degreeGateNormHorizon h
  let ζ := offShortReleaseStripe N i
  let X := (N:ℝ)^offShortReleaseV
  let ρ := 8*S/h
  let E := degreeGateCavityError h S (1000*X^3*ζ) ζ 2 X
  let δ := (1+6*ρ)*Real.exp E-1+ζ
  obtain ⟨hδ,_,_,hη,hBound⟩ := hEta i hi
  have hδ' : 0≤δ := hδ
  have hEq : offNativeNestedCalibration N i=1+δ := by unfold offNativeNestedCalibration δ; ring
  refine ⟨by rw [hEq]; linarith,?_⟩
  intro u hu
  have hLast := hBound u hu
  have hi' : i≤JSP960.BookSingleSurvival.IntegerCut.actualCut offDeepEta N := by
    norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hi ⊢
    exact hi
  obtain ⟨_,_,hh,hInv,_,_,_⟩ := hNum i hi'
  change 1≤h at hh
  change 1/h≤ζ at hInv
  have hp : 0<h := zero_lt_one.trans_le hh
  have hρ : 0≤ρ := div_nonneg (mul_nonneg (by norm_num) (degree_gate_normal_horizon_pos h hp).le) hp.le
  have hζ : 0≤ζ := (div_nonneg (by norm_num) hp.le).trans hInv
  have hρζ : 0≤ρ+ζ := add_nonneg hρ hζ
  have hb : Real.exp (2*((1+2*u:ℕ):ℝ)*δ)≤2 := by linarith only [hLast,hη,hρζ]
  rw [hEq]
  calc
    _ ≤ (Real.exp δ)^(1+2*u) :=
      pow_le_pow_left₀ (by linarith) (by simpa only [add_comm] using Real.add_one_le_exp δ) _
    _ = Real.exp (((1+2*u:ℕ):ℝ)*δ) := by rw [←Real.exp_natCast_mul]
    _ ≤ _ := (Real.exp_le_exp.mpr (by have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (1+2*u)) hδ'; nlinarith)).trans hb

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
