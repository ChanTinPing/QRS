module

public import TrueFourCycleEffectiveSignedPhysicalTail
public import TrueFourCycleEffectiveSignedNativeTailCalibration
public import TrueFourCycleEffectivePhysicalAnchorPackage
public import TrueFourCycleEffectiveSignedConstantEvolution
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 7000000 in
theorem effective_native_occupied_signed_tail {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∃ K : ℕ,∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g,degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let ζ := nativeDegreeMovingStripe N i
      let X := (N:ℝ)^v
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let C := physicalCatalog g T hw
      ∃ τ : CutFace T, ∃ M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)),
        Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
        ∀ (u : GraphVertex g) (α β : ℝ),0≤α→α≤β→β≤degreeGateNormHorizon h→
          let θ := fun e=>effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e
          let A := effectivePhysicalLink g u h
          let W₀ := fun _ : ℝ=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) A
          let W := fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u)
            (effectiveWeightedLink A (effectivePhysicalArrivalRatio g u θ t)
              (effectivePhysicalRimRatio g u θ t))
          let ρ := 3000*X^3*ζ
          ∀ (H : Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ)
            (Q : ℝ), 0≤Q → (∀ j,columnAbs H j≤Q) →
            effectiveOccupiedAbs (fun x y=>h*A x y)
              ((effectiveSignedLeftTail W K α β-effectiveSignedLeftTail W₀ K α β)*H)≤
              (2*h)*((1+2*ρ)^(K+1)*(8*(1+(K:ℝ)*10^K)))*((β-α)^(K+1)/((K+1).factorial:ℝ))*
                (((1+2*ρ)^(K+1)-1)*(2*X)+12000*X^5*ζ*(β-α))*Q := by
  obtain ⟨J,K,hJ⟩ := effective_native_anchor_operator_package ha haε hv hvε
  have hΓ : 0<canonicalBFLGamma := by norm_num [canonicalBFLGamma,canonicalBFLM]
  have hPow : v*(3:ℝ)<canonicalBFLGamma := by linarith only [hΓ,hvε]
  refine ⟨K,?_⟩
  filter_upwards [hJ,effective_native_signed_tail_calibration ha haε hv hvε,
    effective_native_signed_nonauto ha haε hv hvε,native_moving_stripe_jet_feasible v hv hvε,
    native_moving_stripe_uniform_small v 3000 (1/2) 3 (by norm_num) (by norm_num)
      (by exact_mod_cast hPow),eventually_ge_atTop (12:ℕ)] with N hFlat hCal hE hFeas hSmall hN
  intro r i g hg h ζ X T hw C
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  obtain ⟨hh1,hX,hInv,_,_,_,_,_,_⟩ := hFeas i hi
  have hh : 0<h := zero_lt_one.trans_le hh1
  have hX₀ : 0≤X := zero_le_one.trans hX
  have hζ : 0≤ζ := (one_div_nonneg.mpr hh.le).trans hInv
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    unfold h
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨τ,M,hM,hC⟩ := hCal r i g hg
  obtain ⟨τ₁,M₁,hM₁,hF⟩ := hFlat r i g hg
  obtain ⟨τ₂,M₂,hM₂,hS⟩ := hE r i g hg
  have hProf₁ : (fun e=>effectiveCavityPhaseRatio C τ₁ M₁ h (degreeGateNormHorizon h) e) =
      (fun e=>effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e) := by
    funext e t
    exact effective_cavity_phase_profile_unique C τ₁ τ M₁ M hM₁ hM hh e t
  have hProf₂ : (fun e=>effectiveCavityPhaseRatio C τ₂ M₂ h (degreeGateNormHorizon h) e) =
      (fun e=>effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e) := by
    funext e t
    exact effective_cavity_phase_profile_unique C τ₂ τ M₂ M hM₂ hM hh e t
  refine ⟨τ,M,hM,?_⟩
  intro u α β hα hαβ hβ θ A W₀ W ρ H Q hQ₀ hQ
  have hρ : 0≤ρ := by unfold ρ; positivity
  have hρ₁ : ρ≤1/2 := by
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity : 0≤1/√h))
      (by positivity : 0≤3000*X^3)).trans (hSmall i hi)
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
    have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hη1 : (N:ℝ)^(-a)≤1 := by
      rw [←Real.rpow_zero (N:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    linarith only [hRow,mul_le_mul_of_nonneg_right hη1 hh.le]
  let V := fun t=>effectiveWeightedLink A (effectivePhysicalArrivalRatio g u θ t)
    (effectivePhysicalRimRatio g u θ t)
  obtain ⟨hWC,hRel,hWCAP,hA_CAP,hCol⟩ := hC u
  let cK := 1+(K:ℝ)*10^K
  let nU : ℝ := Fintype.card (effectivePhysicalSpoke g u)
  have hFlat₁ : ∀ ts : List ℝ,ts.length=K→∀ x y,|(ts.map V).prod x y|≤cK*nU⁻¹ := by
    intro ts ht x y
    have F := (hF u).2.1 ts x y ht
    rw [hProf₁] at F
    exact F
  have hd₀ : 0≤cK*nU⁻¹ := by unfold cK nU; positivity
  have hFlat₂ := effective_flat_word_extend_one V K hd₀ hFlat₁ hCol
  have hWo (t : ℝ) : effectiveOperatorMatrix (W₀ t)=A := effective_operator_matrix_clm A
  have hWrep (t : ℝ) : effectiveOperatorMatrix (W t)=V t := effective_operator_matrix_clm (V t)
  have hWord (z : Fin (K+1)→ℝ) (_ : EffectiveOrderedMarkWindow z (K+1) α β) :
      ∀ i j, |effectivePhaseWordProduct (fun t=>effectiveOperatorMatrix (W t)) (K+1) z i j|≤
        (8*cK)*nU⁻¹ := by
    intro i j
    rw [effective_phase_word_product_list]
    simp_rw [hWrep]
    exact (hFlat₂ (List.ofFn z) List.length_ofFn i j).trans_eq (by ring)
  have hSuf (t : ℝ) (ht : t∈Set.Icc α β) :
      effectiveTwoMarginals (effectiveOrderedEvolution false α W t) (2*X) ∧
      effectiveTwoMarginals (effectiveOrderedEvolution false α W t -
        effectiveOrderedEvolution false α W₀ t) (12000*X^5*ζ*(t-α)) := by
    have E := hS u false α t hα ht.1 (ht.2.trans hβ)
    rw [hProf₂] at E
    rw [effective_constant_ordered_evolution]
    exact E
  let q := 12000*X^5*ζ*(β-α)
  have habΔ : 0≤β-α := sub_nonneg.mpr hαβ
  have Δbound : (Δ:ℝ)≤2*h := Nat.floor_le (by positivity)
  have hR := effective_signed_physical_left_tail g T hw hPool hSort hBounds hΔ h hh u W W₀
    hWC continuous_const (C:=8) (by norm_num) hWCAP (fun _=>hA_CAP) K
    hα hαβ hβ (d:=8*cK) (ρ:=ρ) (p:=2*X) (q:=q)
    (by unfold cK; positivity) hρ hρ₁ (by positivity) (by unfold q; positivity) hQ₀ H hQ hWo
    (fun t _ i j=>by rw [hWrep]; exact hRel t i j) hWord
    (fun t ht j=>(hSuf t ht).1.2 j)
    (fun t ht j=>((hSuf t ht).2.2 j).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 α) (by positivity)))
  have hκ : 0≤(1+2*ρ)^(K+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  refine hR.trans ?_
  unfold cK q
  gcongr
#print axioms effective_native_occupied_signed_tail
end
end JSP960.TrueFourCycle
