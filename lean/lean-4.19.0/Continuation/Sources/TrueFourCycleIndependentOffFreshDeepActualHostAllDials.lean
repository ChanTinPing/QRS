module

public import TrueFourCycleIndependentOffFreshFixedDialNumericCavity
public import TrueFourCycleIndependentOffFreshJointAllDialDepth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory NormedSpace JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut
open scoped Classical Topology BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 1300000 in
/-- One good actual stopped prefix supplies both calibrations (regular
row and named raw occurrence) at one common finite tape depth over every
physical type and dial. In particular the move-row width and wheel bound are not
sampled on different histories. -/
theorem off_fresh_deep_actual_host_calibration_all_dials {v : ℝ} (hv : 0<v) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, ∀ G : Graph, offDeepWheelGood N i G →
    let h := sharedBFLD N i
    let S := degreeGateNormHorizon h
    let δ := bflSignedWeight offDeepM 1 0*sharedBFLζ N offDeepM offDeepGamma i
    let P := (N:ℝ)^v
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ q∈T,Eligible G q := fun _ hq=>(mem_filter.mp hq).2
    ∀ (X ζ ε : ℝ),1≤X→S≤X→P≤X→δ≤1→δ≤ζ→1/h≤ζ→0<ε→
      3200*X^2*(1000*X^3*ζ)≤1→
    let C := physicalCatalog G T hw
    let K := degreeGateEdgeCatalog T
    let η := degreeGateCavityError h S (1000*X^3*ζ) δ 2 P
    let ρ := 8*S/h
    ∃ D,∀ j≥D,∀ (τ : CutFace T) (a : ℝ≥0∞) [Fact (a≤1)],
      (∀ (e : CutEdge G) (Z : Finset Offer),Z.card≤3→∀ t∈Icc (0:ℝ) 1,
        |(∏ q∈(K.offers e.1)\Z,
          (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 q t).toReal))-
            degreeGateModelQ h t|≤((1+6*ρ)*Real.exp η-1+ε)*degreeGateModelQ h t) ∧
      (∀ (e : CutEdge G) (q : CutFace T),q∈C.offers e→∀ t∈Icc (0:ℝ) 1,
        (K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 q.1 t).toReal≤ρ+ε) := by
  filter_upwards [degree_gate_portable_actual_prefix_semigroup
    (η:=offDeepEta) (a:=offDeepA) (v:=v)
    (by norm_num [offDeepA]) hv (by norm_num [offDeepEta]) (by norm_num [offDeepEta])
    (by norm_num [offDeepA,offDeepEta]) offDeepJ (by norm_num [offDeepJ]) (by norm_num [offDeepEta,offDeepJ]),
    eventually_ge_atTop (12:ℕ)] with N hSG hN
  intro i G hg h S δ P T hw X ζ ε hX hSX hPX hδ1 hδζ hhζ hε hSmall
  have hG := hg.1.2
  have hL := hg.1.1
  have hW := hg.2
  have hM : 3≤offDeepM := by norm_num [offDeepM]
  have hη₀ : 0≤offDeepEta := by norm_num [offDeepEta]
  have hη₁ : offDeepEta≤1/2 := by norm_num [offDeepEta]
  have hMcut : 1/(offDeepM:ℝ)≤offDeepEta := by norm_num [offDeepM,offDeepEta]
  have hi : i≤actualCut offDeepEta N := hG.1
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hh : 0<h := by
    have hB := wheel_integerCut_corridor hN hη₀ hη₁ i hi
    rw [hEq]
    exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le hB.2.2.1
  have hδ : 0≤δ := mul_nonneg (by unfold bflSignedWeight; positivity)
    (portableBFL_zeta_bound (γ:=offDeepGamma) hN hi hη₀ hη₁ hMcut).1.le
  have hP : 0≤P := by dsimp [P]; positivity
  have hRows := off_portable_catalogue_normalized_row G hN hM hη₀ hη₁ hMcut hG
  have hCount (r : CutEdge G) : (((physicalCatalog G T hw).offers r).card:ℝ)/h≤2 := by
    have hR : -δ ≤ 1 - (((physicalCatalog G T hw).offers r).card:ℝ)/h := (abs_le.mp (hRows r)).1
    linarith only [hR,hδ1]
  have hSem : ∀ t∈Icc 0 S,‖exp ℝ ((-t) • physicalTransition G T hw h)‖≤P := by
    intro t ht
    obtain ⟨e,he⟩ := (portableBFL_state_live hN hM hη₀ hη₁ hMcut hG).2.2.1
    let w : CutEdge G := ⟨e,he⟩
    unfold S at ht
    rw [hEq] at ht ⊢
    exact hSG i hi G hL hW w t ht
  obtain ⟨hr,hrC,hSmall',hSmallρ⟩ := off_fresh_fixed_dial_numeric_cavity h S δ P X ζ hh
    (degree_gate_normal_horizon_pos h hh).le hδ hP hX hSX hPX hδζ hhζ hSmall
  rw [←degree_gate_physical_gate_transition G T hw h] at hSem
  exact off_fresh_joint_uniform_all_dials G T hw (B:=2) hh hr hrC hδ
    (by norm_num) hP hε hSmall' hSmallρ hSem hCount hRows

#print axioms off_fresh_deep_actual_host_calibration_all_dials
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
