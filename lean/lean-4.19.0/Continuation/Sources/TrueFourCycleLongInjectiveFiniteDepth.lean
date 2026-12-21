module

public import TrueFourCycleLongInjectiveSingleFace
public import TrueFourCycleIndependentOffFreshFixedDialNumericCavity
public import TrueFourCycleIndependentOffFreshJointAllDialDepth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory NormedSpace JSP960.TerminalDegreeAdaptive JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut
open scoped Classical Topology BigOperators ENNReal
noncomputable section

/-- Finite regular/marked band supplied by the sharp moving rows and
old physical semigroup at the identical integer cut. The finite all-dial
joint transfer is reused from its independent source, not reproved. -/
theorem longInjective_actual_finite_all_dials {a v : ℝ} (ha : 0<a) (hv : 0<v)
    (haε : a/4≤2*sharedCutEta) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, ∀ G : Graph, t4ActualGood N a i G →
    sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G →
    let h := sharedBFLD N i
    let S := degreeGateNormHorizon h
    let δ := longInjectiveDelta N i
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
  filter_upwards [degree_gate_actual_prefix_semigroup ha hv haε,eventually_ge_atTop (12:ℕ)]
    with N hSG hN
  intro i G hOld hSharp h S δ P T hw X ζ ε hX hSX hPX hδ1 hδζ hhζ hε hSmall
  have hi : i≤lowerCommonSteps N := hSharp.1
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hh : 0<h := by
    unfold h sharedBFLD
    exact mul_pos (by exact_mod_cast (show 0<N by omega))
      (pow_pos (longInjective_density_pos hN hi) _)
  obtain ⟨hζ,_⟩ := sharedBFL_zeta_bound (M:=canonicalBFLM) (γ:=longInjectiveGamma)
    hN hi (by norm_num [canonicalBFLM])
  have hδ : 0≤δ := mul_nonneg (by unfold bflSignedWeight; positivity) hζ.le
  have hP : 0≤P := by dsimp [P]; positivity
  have hData := sharedBFL_state_live hN (by norm_num [canonicalBFLM])
    (by norm_num [canonicalBFLM]) hSharp
  have hRows (w : CutEdge G) : |1-(((physicalCatalog G T hw).offers w).card:ℝ)/h|≤δ := by
    have hRow := hData.2.2.2.2 w.val (List.mem_toFinset.mp w.2)
    rw [←incidence_live_eq_tracking,incidence_eq_edgeHitChoices,
      ←degree_gate_physical_offers_card_exact G T hw w] at hRow
    have H := div_le_div_of_nonneg_right hRow hh.le
    change |(((physicalCatalog G T hw).offers w).card:ℝ)-h|/h≤δ*h/h at H
    rw [mul_div_cancel_right₀ _ hh.ne'] at H
    rw [show 1-(((physicalCatalog G T hw).offers w).card:ℝ)/h =
        (h-(((physicalCatalog G T hw).offers w).card:ℝ))/h by
          rw [sub_div,div_self hh.ne'],abs_div,abs_of_pos hh,abs_sub_comm]
    exact H
  have hCount (w : CutEdge G) : (((physicalCatalog G T hw).offers w).card:ℝ)/h≤2 := by
    linarith only [(abs_le.mp (hRows w)).1,hδ1]
  have hSem : ∀ t∈Icc 0 S,‖exp ℝ ((-t) • ((physicalCatalog G T hw).degreeGateIncidence
      (degree_gate_physical_catalog_incident G T hw)).transition h)‖≤P := by
    intro t ht
    obtain ⟨e,he⟩ := hData.2.2.1
    let w : CutEdge G := ⟨e,he⟩
    rw [degree_gate_physical_gate_transition,hEq]
    exact hSG i hi G hOld w t (by simpa only [S,hEq] using ht)
  obtain ⟨hr,hrC,hSmall',hSmallρ⟩ := off_fresh_fixed_dial_numeric_cavity h S δ P X ζ hh
    (degree_gate_normal_horizon_pos h hh).le hδ hP hX hSX hPX hδζ hhζ hSmall
  exact off_fresh_joint_uniform_all_dials G T hw hh hr hrC hδ
    (by norm_num) hP hε hSmall' hSmallρ hSem hCount hRows

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
