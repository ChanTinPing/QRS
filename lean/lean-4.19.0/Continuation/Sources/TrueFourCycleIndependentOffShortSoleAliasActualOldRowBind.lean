module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldCellEnvelope
public import TrueFourCycleIndependentOffShortActualReleaseRowCap
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

/-- One actual depth works for every good host, root and dial.
The multiplicative H is a near-unit row error, not an absolute
sum of clock errors. Derive its full power directly from the
relative dial budget already proved on this integer grid. -/
theorem off_short_old_actual_all_dial_sector_envelope (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      let J := offShortReleaseCutoff L N
      ∃ D : ℕ,∀ d≥D+J+1,∀ G,offShortReleaseGood N i G→
      ∀ dial∈Icc (0:ℝ) 1,∀ a b k : ℕ,k+1+a+b≤J →
      ∀ z∈degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G,
      |degreeGateNativeMarkedCoefficient N d G 1 dial z| ≤
        (4*degreeGateModelQ h 1)*degreeGateForkMass h a b (k+1) 1 := by
  have hv : 0<offShortReleaseV := off_short_release_exponents.1
  have hv5 : 5*offShortReleaseV<offDeepGamma := by
    norm_num [offShortReleaseV,offDeepEta,offDeepGamma,offDeepM]
  filter_upwards [off_short_release_actual_all_dial_depth,off_short_release_actual_eta L,
    off_fresh_short_deep_gradient_parameters hv hv5] with N hDepth hEta hNums
  intro i hi h J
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
  have hNum := hEta i hi
  rw [hEq] at hNum
  obtain ⟨hδ,_,_,hη,hPower⟩ := hNum
  change 0 ≤ δ at hδ
  let H := 1+δ
  have hH : 1≤H := by
    change 1 ≤ 1+δ
    linarith only [hδ]
  have hPower' : H^(1+2*J)≤2 := by
    have hBound := hPower J (Nat.le_succ J)
    have hPos : 0≤((1+2*J:ℕ):ℝ)*δ := by positivity
    have hOne : H≤Real.exp δ := by unfold H; linarith [Real.add_one_le_exp δ]
    calc
      _ ≤ (Real.exp δ)^(1+2*J) := pow_le_pow_left₀ (by linarith) hOne _
      _ = Real.exp (((1+2*J:ℕ):ℝ)*δ) := by rw [←Real.exp_natCast_mul]
      _ ≤ Real.exp (2*((1+2*J:ℕ):ℝ)*δ) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [hPos]
      _ ≤ 2 := by linarith only [hBound,hη,hρ,hζ]
  have hD := hDepth i hi
  rw [hEq] at hD
  obtain ⟨D,hD⟩ := hD
  refine ⟨D,?_⟩
  intro d hd G hg dial hdial a b k hk z hz
  let w := ENNReal.ofReal dial
  let : Fact (w≤1) := ⟨by unfold w; simpa using ENNReal.ofReal_le_ofReal hdial.2⟩
  have hCal : DegreeGatePhysicalRowCal N D G w h H := by
    intro τ hτ j hj e Z hZ t ht
    let K := degreeGateEdgeCatalog (liveProposals (physicalCompleteOffers N) G)
    have he := (hD G hg.2.2 hg.1 j hj ⟨τ,hτ⟩ w).1 e Z hZ t ht
    have hu := (abs_le.mp he).2
    change (∏ q∈(K.offers e.val)\Z,
      (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ w) j e.val q t).toReal)) -
        degreeGateModelQ h t ≤ δ*degreeGateModelQ h t at hu
    calc
      _ ≤ ∏ q∈(K.offers e.val)\Z,
          (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ w) j e.val q t).toReal) := by
        apply Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
        intro q _
        rw [degree_gate_gated_branch_regular_factor K τ w]
        rw [ENNReal.toReal_mul]
        change (1-(if q=τ then w else 0) : ℝ≥0∞).toReal *
          (1-K.gatedRegularHit (degreeGateFixedTypeClock τ w) j e.val q t).toReal ≤ _
        rw [ENNReal.toReal_sub_of_le (gated_regular_hit_le_one K _ _ _ _ _)
          ENNReal.one_ne_top, ENNReal.toReal_one]
        apply mul_le_of_le_one_left
        · rw [←ENNReal.toReal_one]
          exact sub_nonneg.mpr (ENNReal.toReal_mono ENNReal.one_ne_top
            (gated_regular_hit_le_one K _ _ _ _ _))
        · have hGate : (1-(if q=τ then w else 0) : ℝ≥0∞) ≤ 1 := tsub_le_self
          simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hGate
      _ ≤ (1+δ)*degreeGateModelQ h t := by
        rw [add_mul,one_mul]
        linarith only [hu]
  exact off_short_old_actual_cell_envelope N d D k a b J G h H dial
    hh' hH hd hk hdial hPower' hCal z hz

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
