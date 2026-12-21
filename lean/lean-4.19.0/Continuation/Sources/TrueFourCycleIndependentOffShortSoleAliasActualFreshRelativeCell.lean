module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshFullAtlas
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

/-- Actual fresh cells at the true accepted h. The signed main
coefficient includes the length of the common positive trunk;
only its calibrated relative error is taken absolutely. -/
theorem off_short_actual_fresh_relative_cell (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let J := offShortReleaseCutoff L N
    let η := offShortReleaseRelativeEta N i
    ∃ D : ℕ,∀ d≥D+J+1,∀ a b k : ℕ,k+1+a+b≤J →
    ∀ G,offShortReleaseGood N i G→∀ dial∈Icc (0:ℝ) 1,
    ∀ (base : Offer) (shared : Bool) (B : ℕ),
    ∀ A : Finset DegreeGateHostMarkedObject,
      A⊆offShortActualFreshSelected N d k a b L B G base shared →
      let M := degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1
      |(∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 dial z)-
        (A.card:ℝ)*((-1:ℝ)^(k+1+a+b)*M)|≤(A.card:ℝ)*(η*M) := by
  have hv : 0<offShortReleaseV := off_short_release_exponents.1
  have hv5 : 5*offShortReleaseV<offDeepGamma := by
    norm_num [offShortReleaseV,offDeepEta,offDeepGamma,offDeepM]
  filter_upwards [off_short_release_actual_all_dial_depth,off_short_release_actual_eta L,
    off_fresh_short_deep_gradient_parameters hv hv5] with N hDepth hEta hNums
  intro i hi h J η
  let S := degreeGateNormHorizon h
  let ζ := offShortReleaseStripe N i
  let X := (N:ℝ)^offShortReleaseV
  let E := degreeGateCavityError h S (1000*X^3*ζ) ζ 2 X
  let ρ := 8*S/h
  let δ := (1+6*ρ)*Real.exp E-1+ζ
  have hi' : i≤actualCut offDeepEta N := by
    norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hi ⊢
    exact hi
  have hEq : sharedBFLD N i=h := by
    change sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨_,_,hh,hInv,_,_,_⟩ := hNums i hi'
  rw [hEq] at hh hInv
  have hh' : 0<h := by linarith
  have hζ : 0≤ζ := (div_nonneg (by norm_num) hh'.le).trans hInv
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh').le
  have hρ : 0≤ρ := by unfold ρ; positivity
  have hn := hEta i hi
  rw [hEq] at hn
  obtain ⟨hδ₀,hδ₁,_,hη,hBudget⟩ := hn
  have hD := hDepth i hi
  rw [hEq] at hD
  obtain ⟨D,hD⟩ := hD
  refine ⟨D,?_⟩
  intro d hd a b k hk G hg dial hb base shared B A hA M
  let w := ENNReal.ofReal dial
  letI : Fact (w≤1) := ⟨by unfold w; simpa using ENNReal.ofReal_le_ofReal hb.2⟩
  have hw : w.toReal=dial := ENNReal.toReal_ofReal hb.1
  have hl : D+(k+1+a)+1≤d := by omega
  have hr : D+(k+1+b)+1≤d := by omega
  have hL₀ : k+1+a-(k+1)=a := by omega
  have hR₀ : k+1+b-(k+1)=b := by omega
  have hSmall : Real.exp (2*((1+2*((k+1+a)+((k+1+b)-(k+1))):ℕ):ℝ)*δ)-1+2*(ρ+ζ)≤η := by
    rw [hR₀]
    exact hBudget (k+1+a+b) (by omega)
  have hGeo (z : DegreeGateHostMarkedObject) (hz : z∈A) :=
    off_short_actual_fresh_selected_full_atlas N d k a b L B G base shared z (hA hz)
  have hRow := hD G hg.2.2 hg.1
  have hC := off_short_sole_alias_actual_geometry_tip_sum N d D (k+1+a) (k+1+b) (k+1)
    G w h δ (ρ+ζ) hh' hδ₀ hδ₁ (add_nonneg hρ hζ) hl hr A id
    (fun τ j hj e Z hZ t ht=>(hRow j hj τ w).1 e Z hZ t ht)
    (fun τ j hj e v hv t ht=>(hRow j hj τ w).2 e v hv t ht)
    (hSmall.trans hη) (fun z hz=>(hGeo z hz).1) (fun z hz=>(hGeo z hz).2)
  rw [hw,hL₀,hR₀] at hC
  have hM : 0≤M := by
    unfold M degreeGateModelQ
    exact mul_nonneg (by positivity) (degree_gate_fork_mass_pos h hh' a b (k+1))
  exact hC.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by simpa only [hR₀] using hSmall) hM) (by positivity))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
