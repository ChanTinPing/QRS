module

public import TrueFourCycleIndependentOffShortActualFixedStepPrice
public import TrueFourCycleIndependentOffShortActualReleaseHarmonic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

def offShortReleaseLiveFloor (N i : ℕ) : ℝ :=
  wheelCutMass (lowerCommonM₀ N) i*wheelCutDensity N (lowerCommonM₀ N) i/6

/-- The accepted-step price used by the concrete retained endpoint,
with the true gradient and the live-triangle floor already substituted. -/
theorem off_short_release_concrete_endpoint_hSum
    (L : ℕ) (J : ℕ→ℕ→ℕ) (η M : ℕ→ℕ→ℝ) (Cw Cr Ce : ℝ)
    (hCw : 0≤Cw) (hCr : 0≤Cr) (hCe : 0≤Ce)
    (hScalar : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      let q := degreeGateModelQ h 1
      let W := offShortReleasePortWidth N L h
      let R := (N:ℝ)^offShortReleaseV+(3*Real.exp 2)*h*η N i+
        (12*Real.exp 1)*M N i*degreeGateNormHorizon h+
        (9*Real.exp 4)*(2:ℝ)⁻¹^(J N i+1)*h^2
      0<h ∧ (N:ℝ)^(2*offDeepEta)≤h ∧ 0≤q ∧ q≤(Real.sqrt h)⁻¹ ∧
      0≤W ∧ 0≤R ∧ W/((N:ℝ)*h)≤Cw*(N:ℝ)^(offDeepEta/20) ∧
      R≤(N:ℝ)^offShortReleaseV+
        Ce*(N:ℝ)^(4*offShortReleaseV+offFreshShortSigma)*Real.sqrt h+
        Cr*(N:ℝ)^(offDeepEta/20)) :
    Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),
      (2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
        offShortActualEndpointBudget N i
          ((N:ℝ)^offShortReleaseV*offShortReleasePortWidth N L (wheelCutDensity N (lowerCommonM₀ N) i))
          (degreeGateModelQ (wheelCutDensity N (lowerCommonM₀ N) i) 1*
            offShortReleasePortWidth N L (wheelCutDensity N (lowerCommonM₀ N) i))
          (η N i) (M N i) (J N i+1))/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  let C : ℝ := 12^4*28040*bflSignedWeight offDeepM 1 0
  have hC : 0≤C := by unfold C bflSignedWeight; positivity
  apply off_short_release_actual_harmonic_budget _ (4*C*Cw*(1+Ce+Cr)) (by positivity)
  filter_upwards [hScalar,off_short_release_actual_harmonic_grid,eventually_ge_atTop (1:ℕ)]
    with N hN hGrid hn
  intro i hi
  have hi' := Finset.mem_range.mp hi
  let m := lowerCommonM₀ N-3*(i:ℝ)
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  let q := degreeGateModelQ h 1
  let W := offShortReleasePortWidth N L h
  let R := (N:ℝ)^offShortReleaseV+(3*Real.exp 2)*h*η N i+
        (12*Real.exp 1)*M N i*degreeGateNormHorizon h+
        (9*Real.exp 4)*(2:ℝ)⁻¹^(J N i+1)*h^2
  obtain ⟨hh,hThin,hq,hq',hW,hR,hWU,hRU⟩ := hN i hi'
  have hM : 0< m := by
    have hs : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi'.le
    unfold m
    linarith only [hGrid.1,hs]
  have hHEq : sharedBFLD N i=h := by
    unfold h
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hn
  have hN0 : (0:ℝ)≤N := by linarith
  have hPrice := off_short_release_fixed_step_price (N:ℝ) m h q C W R Cw Cr Ce
    hN1 hM hh hThin hq hq' hC hW hR hCw hCr hCe hWU hRU
  have hEq : (2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
        offShortActualEndpointBudget N i ((N:ℝ)^offShortReleaseV*W) (q*W)
          (η N i) (M N i) (J N i+1) =
      (2*(C*Real.sqrt (N:ℝ)*(N:ℝ)^offShortReleaseGradientExponent/Real.sqrt h)/(m*h/6))*
        (q*W*R) := by
    unfold offShortReleaseGradientBound offShortReleaseLiveFloor offShortActualEndpointBudget
    rw [hHEq]
    change (2*(C*Real.sqrt (N:ℝ)*(N:ℝ)^offShortReleaseGradientExponent/Real.sqrt h)/(m*h/6))*_ = _
    congr 1
    unfold R q
    ring
  rw [hEq]
  exact ⟨by positivity,hPrice⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
