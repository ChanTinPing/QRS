module

public import TrueFourCycleEffectivePhysicalAnchorFixedWord
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 3000000 in
theorem effective_native_anchor_fixed_word {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ J : ℕ, ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g, degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let C := physicalCatalog g T hw
      ∃ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
        Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
        ∀ (u : GraphVertex g) (ts : List ℝ) (x y : effectivePhysicalSpoke g u), ts.length=J →
          let θ := fun e=>effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e
          let W := fun t=>effectiveWeightedLink (effectivePhysicalLink g u h) (effectivePhysicalArrivalRatio g u θ t)
              (effectivePhysicalRimRatio g u θ t)
          |(ts.map W).prod x y| ≤ (1+(J:ℝ)*10^J)*(Fintype.card (effectivePhysicalSpoke g u):ℝ)⁻¹ := by
  let w := bflSignedWeight canonicalBFLM 1 0
  let b := a/(8*((2^(37:ℕ):ℕ):ℝ))
  let η := min b (canonicalBFLGamma-3*v)/2
  obtain ⟨hη,hScalar⟩ := effective_anchor_actual_scalar_budget ha hv hvε
  obtain ⟨J,hJ⟩ := exists_nat_ge (1/η)
  have hK : 1≤η*(J:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hη).mp hJ
  refine ⟨J,?_⟩
  filter_upwards [effective_native_phase_family_of_strong_prefix ha haε hv hvε,
    effective_native_anchor_power_of_strong_prefix ha haε,
    hScalar,eventually_ge_atTop (12:ℕ)]
    with N hPhase hPower hScalarN hN
  intro r i g hg h T hw C
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hNpos : (0:ℝ)<N := zero_lt_one.trans_le hN1
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  obtain ⟨hD1,hD2,_,hζN,hζ⟩ := native_moving_stripe_pointwise N hN i hi
  have hh : 0<h := zero_lt_one.trans_le hD1
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    unfold h
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨τ,M,hM,hC,hClose⟩ := hPhase r i g hg
  refine ⟨τ,M,hM,?_⟩
  intro u ts x y hts θ W
  let ε := 1000*((N:ℝ)^v)^3*nativeDegreeMovingStripe N i
  let δ := (N:ℝ)^(-η)
  have hζ0 : 0≤nativeDegreeMovingStripe N i := (by positivity : 0≤1/√(sharedBFLD N i)).trans hζN
  have hε : 0≤ε := by
    unfold ε
    positivity
  have hεP : ε≤1000*w*(N:ℝ)^(-(canonicalBFLGamma-3*v)) := by
    calc
      _ ≤ (1000*((N:ℝ)^v)^3)*(w*(N:ℝ)^(-canonicalBFLGamma)) :=
        mul_le_mul_of_nonneg_left hζ (by positivity)
      _ = _ := by
        rw [←Real.rpow_mul_natCast hNpos.le v 3]
        have hx : v*(3:ℝ)+ -canonicalBFLGamma=-(canonicalBFLGamma-3*v) := by ring
        calc
          _ = (1000*w)*((N:ℝ)^(v*(3:ℝ))*(N:ℝ)^(-canonicalBFLGamma)) := by
            push_cast
            ring
          _ = _ := by rw [←Real.rpow_add hNpos,hx]
  obtain ⟨hε1,hNum⟩ := hScalarN ε hε hεP
  obtain ⟨_,_,hGeo⟩ := complete_accepted_geometry hg.1.1.1.2.1
  have hSort (f : Edge) (hf : f∈g.toFinset) : f.1<f.2 := (hGeo f (List.mem_toFinset.mp hf)).1
  have hBounds (f : Edge) (hf : f∈g.toFinset) : f.2<N := (hGeo f (List.mem_toFinset.mp hf)).2
  have hPool := degree_gate_complete_pool_of_geometry N g
    (fun f hf=>hBounds f (List.mem_toFinset.mpr hf))
  let Δ := ⌊2*h⌋₊
  have hΔ : ∀ f∈g.toFinset,(edgeHitChoices T f).card≤Δ := by
    intro f hf
    apply (Nat.le_floor_iff (by positivity)).mpr
    have hRow := (abs_le.mp (hg.1.1.1.2.2 f hf)).2
    rw [←hEq] at hRow
    have hη1 : (N:ℝ)^(-a)≤1 := by
      rw [←Real.rpow_zero (N:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    linarith only [hRow,mul_le_mul_of_nonneg_right hη1 hh.le]
  have hCap : (Δ:ℝ)*h⁻¹≤2 := by
    have hF := Nat.floor_le (show 0≤2*h by positivity)
    exact (mul_le_mul_of_nonneg_right hF (inv_nonneg.mpr hh.le)).trans_eq
      (by rw [mul_assoc,mul_inv_cancel₀ hh.ne',mul_one])
  have hWheel : ‖localLinkDiscrepancy (physicalTransition g T hw h) (graphLeft g) (graphRight g) u‖
       +3*ε*((Δ:ℝ)*h⁻¹) ≤ δ := by
    have hW := hPower i hi g hg.1 u
    rw [←hEq] at hW
    have h6 : 3*ε*((Δ:ℝ)*h⁻¹)≤6*ε :=
      (mul_le_mul_of_nonneg_left hCap (by positivity)).trans_eq (by ring)
    exact (add_le_add hW h6).trans hNum
  have hKW : 1≤η*(ts.length:ℝ) := by rw [hts]; exact hK
  have h := effective_physical_ratio_fixed_word g T hw hPool hSort hBounds hΔ h hh hCap u θ
    hε hε1 (by omega : 1≤N) hClose hWheel ts hKW x y
  change |(ts.map W).prod x y|≤(1+(ts.length:ℝ)*10^ts.length)*
    (Fintype.card (effectivePhysicalSpoke g u):ℝ)⁻¹ at h
  simpa only [hts] using h

#print axioms effective_native_anchor_fixed_word
end
end JSP960.TrueFourCycle
