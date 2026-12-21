module

public import TrueFourCycleEffectivePhysicalAnchorJoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 1800000 in
theorem effective_native_anchor_positive_caps {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ (η : ℝ),0<η ∧ ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g, degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let C := physicalCatalog g T hw
      ∃ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
        Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
        ∀ (u : GraphVertex g),
          let θ := fun e=>effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e
          let W := fun t=>effectiveWeightedLink (effectivePhysicalLink g u h) (effectivePhysicalArrivalRatio g u θ t)
            (effectivePhysicalRimRatio g u θ t)
          (∀ t x,rowAbs (W t) x≤1+(N:ℝ)^(-η)) ∧
          (∀ t y,columnAbs (W t) y≤1+(N:ℝ)^(-η)) ∧
          ∀ t x y, |W t x y|≤4/h := by
  let w := bflSignedWeight canonicalBFLM 1 0
  let b := a/(8*((2^(37:ℕ):ℕ):ℝ))
  let η := min b (canonicalBFLGamma-3*v)/2
  obtain ⟨hη,hScalar⟩ := effective_anchor_actual_scalar_budget ha hv hvε
  refine ⟨η,hη,?_⟩
  filter_upwards [effective_native_phase_family_of_strong_prefix ha haε hv hvε,
    hScalar,eventually_ge_atTop (12:ℕ)] with N hPhase hScalarN hN
  intro r i g hg h T hw C
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hNpos : (0:ℝ)<N := zero_lt_one.trans_le hN1
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  obtain ⟨hD1,_,_,hζN,hζ⟩ := native_moving_stripe_pointwise N hN i hi
  have hh : 0<h := zero_lt_one.trans_le hD1
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    unfold h
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨τ,M,hM,_,hClose⟩ := hPhase r i g hg
  refine ⟨τ,M,hM,?_⟩
  intro u θ W
  let ε := 1000*((N:ℝ)^v)^3*nativeDegreeMovingStripe N i
  have hζ0 : 0≤nativeDegreeMovingStripe N i := (by positivity : 0≤1/√(sharedBFLD N i)).trans hζN
  have hε : 0≤ε := by unfold ε; positivity
  have hεP : ε≤1000*w*(N:ℝ)^(-(canonicalBFLGamma-3*v)) := by
    calc
      _ ≤ (1000*((N:ℝ)^v)^3)*(w*(N:ℝ)^(-canonicalBFLGamma)) :=
        mul_le_mul_of_nonneg_left hζ (by positivity)
      _ = _ := by
        rw [←Real.rpow_mul_natCast hNpos.le v 3]
        have hx : v*(3:ℝ)+ -canonicalBFLGamma=-(canonicalBFLGamma-3*v) := by ring
        calc
          _ = (1000*w)*((N:ℝ)^(v*(3:ℝ))*(N:ℝ)^(-canonicalBFLGamma)) := by push_cast; ring
          _ = _ := by rw [←Real.rpow_add hNpos,hx]
  obtain ⟨hε1,hNum⟩ := hScalarN ε hε hεP
  obtain ⟨_,_,hGeo⟩ := complete_accepted_geometry hg.1.1.1.2.1
  have hSort (f : Edge) (hf : f∈g.toFinset) : f.1<f.2 := (hGeo f (List.mem_toFinset.mp hf)).1
  have hBounds (f : Edge) (hf : f∈g.toFinset) : f.2<N := (hGeo f (List.mem_toFinset.mp hf)).2
  have hPool := degree_gate_complete_pool_of_geometry N g
    (fun f hf=>hBounds f (List.mem_toFinset.mpr hf))
  let σ := (N:ℝ)^(-a)
  change σ+(N:ℝ)^(-b)+6*ε≤(N:ℝ)^(-η) at hNum
  have hσ0 : 0≤σ := Real.rpow_nonneg hNpos.le _
  have hσ1 : σ≤1 := by
    unfold σ
    rw [←Real.rpow_zero (N:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  let Δ := ⌊(1+σ)*h⌋₊
  have hΔ : ∀ f∈g.toFinset,(edgeHitChoices T f).card≤Δ := by
    intro f hf
    apply (Nat.le_floor_iff (by positivity)).mpr
    have hRow := (abs_le.mp (hg.1.1.1.2.2 f hf)).2
    rw [←hEq] at hRow
    change ((edgeHitChoices T f).card:ℝ) ≤ (1+σ)*h
    linarith only [hRow]
  have hCap : (Δ:ℝ)*h⁻¹≤1+σ := by
    have hFloor := Nat.floor_le (show 0≤(1+σ)*h by positivity)
    exact (mul_le_mul_of_nonneg_right hFloor (inv_nonneg.mpr hh.le)).trans_eq
      (by rw [mul_assoc,mul_inv_cancel₀ hh.ne',mul_one])
  have hMain : (1+3*ε)*((Δ:ℝ)*h⁻¹)≤1+(N:ℝ)^(-η) := by
    have hC : (1+3*ε)*(1+σ)≤1+σ+6*ε := by
      nlinarith only [mul_le_mul_of_nonneg_left hσ1 hε]
    have hζb := Real.rpow_nonneg hNpos.le (-b)
    exact (mul_le_mul_of_nonneg_left hCap (by positivity)).trans
      (hC.trans (by linarith only [hNum,hζb]))
  have hWeighted (t : ℝ) := effective_physical_weighted_bounds g T hw hPool hSort hBounds
    hΔ h hh u (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)
    hε hε1 (fun x y=>hClose y.1 t) (effective_physical_rim_ratio_close g u θ hε hClose t)
  refine ⟨fun t x=>((hWeighted t).1 x).trans hMain,fun t y=>((hWeighted t).2.1 y).trans hMain,?_⟩
  intro t x y
  have hCell := effective_weighted_link_entry_abs (effectivePhysicalLink g u h)
    (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)
    hε hε1 x y (effective_physical_link_nonneg g u hh.le x y)
    (hClose y.1 t) (effective_physical_rim_ratio_close g u θ hε hClose t x y)
  refine hCell.trans ?_
  have hField : effectivePhysicalLink g u h x y≤h⁻¹ := by
    unfold effectivePhysicalLink
    split
    · rfl
    · exact inv_nonneg.mpr hh.le
  exact (mul_le_mul (by linarith : 1+3*ε≤4) hField
    (effective_physical_link_nonneg g u hh.le x y) (by norm_num : 0≤(4:ℝ))).trans_eq (by rw [div_eq_mul_inv])

#print axioms effective_native_anchor_positive_caps
end
end JSP960.TrueFourCycle
