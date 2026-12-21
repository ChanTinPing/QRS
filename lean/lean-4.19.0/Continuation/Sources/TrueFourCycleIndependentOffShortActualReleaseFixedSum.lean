module

public import TrueFourCycleIndependentOffShortActualReleaseEta
public import BookPrivateCavitySameMStaticTrueDegreeGateHostInverseRootModel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.RemovalTerminalLaw
open scoped Topology BigOperators
noncomputable section

def offShortReleaseMAt (B L N i : ℕ) : ℝ :=
  offShortReleaseEffectiveM B L N (wheelCutDensity N (lowerCommonM₀ N) i)
    (offShortReleaseStripe N i)

/-- The actual budget in 4d2037d4 with no assumed hScalar, no supplied
rate constant, and the original accepted-step cut. -/
theorem off_short_release_endpoint_fixed_hSum (B L : ℕ) :
    Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),
      (2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
        offShortActualEndpointBudget N i
          ((N:ℝ)^offShortReleaseV*offShortReleasePortWidth N L (wheelCutDensity N (lowerCommonM₀ N) i))
          (degreeGateModelQ (wheelCutDensity N (lowerCommonM₀ N) i) 1*
            offShortReleasePortWidth N L (wheelCutDensity N (lowerCommonM₀ N) i))
          (offShortReleaseRelativeEta N i) (offShortReleaseMAt B L N i)
          (offShortReleaseCutoff L N+1))/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  obtain ⟨Cw,hCw,hWidth⟩ := off_short_release_port_width_scalar L
  obtain ⟨Cr,hCr,hRelax⟩ := off_short_release_relaxation_scalar B L
  let Ce := (3*Real.exp 2)*10000*(Real.exp 1)^2*bflSignedWeight offDeepM 1 0
  have hCe : 0≤Ce := by unfold Ce bflSignedWeight; positivity
  refine off_short_release_concrete_endpoint_hSum L (fun N _=>offShortReleaseCutoff L N)
    offShortReleaseRelativeEta (offShortReleaseMAt B L) Cw (Cr+9*Real.exp 4) Ce hCw
    (by positivity) hCe ?_
  have hv := off_short_release_exponents.1
  have hv5 : 5*offShortReleaseV<offDeepGamma := by
    norm_num [offShortReleaseV,offDeepEta,offDeepGamma,offDeepM]
  filter_upwards [hWidth,hRelax,off_short_release_cutoff_scalar L,
    off_fresh_short_deep_gradient_parameters hv hv5,eventually_ge_atTop (12:ℕ)]
    with N hW hR hCut hNum hN
  intro i hi h q W R
  have hi' : i≤actualCut offDeepEta N := by
    have hLe := hi.le
    norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hLe ⊢
    exact hLe
  have hn0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hEq : sharedBFLD N i=h := by
    unfold h
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨_,_,hLo,hUp⟩ := wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
    (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi'
  have hh : 1≤h := (Real.one_le_rpow hn1 (by norm_num [offDeepEta])).trans hLo
  have hh' : 0<h := by linarith
  obtain ⟨_,_,_,hInv,hζ1,_,_⟩ := hNum i hi'
  let ζ := offShortReleaseStripe N i
  have hζ : 0≤ζ := (div_nonneg (by norm_num) (by rw [hEq]; exact hh'.le)).trans hInv
  obtain ⟨hR0,hRU,hM⟩ := hR h ζ hh hUp hζ hζ1
  have hM' : (12*Real.exp 1)*offShortReleaseMAt B L N i*degreeGateNormHorizon h=
      offShortReleaseRelaxationPrice B L N h ζ := hM
  have hp : 0<sharedBFLp N i := (Real.rpow_pos_of_pos hn0 _).trans_le
    (portableBFL_density_ceil (M:=offDeepM) hN hi' (by norm_num [offDeepEta]) (by norm_num [offDeepEta])
      (by norm_num [offDeepEta,offDeepM]))
  have hStripe : ζ=bflSignedWeight offDeepM 1 0*((N:ℝ)^offFreshShortSigma/Real.sqrt h) := by
    unfold ζ offShortReleaseStripe offFreshShortSigma
    rw [degree_gate_moving_stripe_factor N offDeepM i offDeepGamma (by omega) hp,hEq]
  have hη : (3*Real.exp 2)*h*offShortReleaseRelativeEta N i =
      Ce*((N:ℝ)^(4*offShortReleaseV+offFreshShortSigma))*Real.sqrt h := by
    unfold offShortReleaseRelativeEta
    change (3*Real.exp 2)*h*(10000*(Real.exp 1)^2*((N:ℝ)^offShortReleaseV)^4*ζ)=_
    rw [hStripe,Real.rpow_add hn0,←Real.rpow_mul_natCast hn0.le]
    have he : offShortReleaseV*(4:ℕ)=4*offShortReleaseV := by norm_num; ring
    rw [he]
    unfold Ce
    field_simp [Real.sqrt_ne_zero'.mpr hh']
    linear_combination -(30000 * (Real.exp 2)^2 * (N:ℝ)^(4*offShortReleaseV) *
      bflSignedWeight offDeepM 1 0 * (N:ℝ)^offFreshShortSigma) * (Real.sq_sqrt hh'.le)
  have hTail := (hCut.2 h hh hUp).2
  have hSlack := Real.one_le_rpow hn1 (show 0≤offDeepEta/20 by norm_num [offDeepEta])
  have hScale := mul_le_mul_of_nonneg_left hSlack (show 0≤9*Real.exp 4 by positivity)
  rw [mul_one] at hScale
  have hTail' := hTail.trans hScale
  have hW0 : 0≤W := by
    have := (degree_gate_normal_horizon_pos h hh').le
    unfold W offShortReleasePortWidth offShortReleaseLocalWidth
    positivity
  refine ⟨hh',hLo,Real.exp_nonneg _,degree_gate_model_q_le_inverse_sqrt hh',hW0,?_,
    hW h hh hUp,?_⟩
  · unfold R
    rw [hη,hM']
    have hEta0 : 0≤Ce*((N:ℝ)^(4*offShortReleaseV+offFreshShortSigma))*Real.sqrt h :=
      mul_nonneg (mul_nonneg hCe (Real.rpow_nonneg hn0.le _)) (Real.sqrt_nonneg h)
    have hTail0 : 0≤(9*Real.exp 4)*(2:ℝ)⁻¹^(offShortReleaseCutoff L N+1)*h^2 :=
      mul_nonneg (mul_nonneg (by positivity) (by positivity)) (sq_nonneg h)
    exact add_nonneg (add_nonneg (add_nonneg (Real.rpow_nonneg hn0.le _) hEta0) hR0) hTail0
  · unfold R
    rw [hη,hM']
    nlinarith only [hRU,hTail']

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
