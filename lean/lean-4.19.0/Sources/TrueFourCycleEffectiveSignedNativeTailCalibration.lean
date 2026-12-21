module

public import TrueFourCycleEffectiveSignedWordExtend
public import TrueFourCycleEffectiveSignedNativeNonautonomous
@[expose] public section
namespace JSP960.TrueFourCycle
open Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 4800000 in
theorem effective_native_signed_tail_calibration {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g,degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let ζ := nativeDegreeMovingStripe N i
      let X := (N:ℝ)^v
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let C := physicalCatalog g T hw
      ∃ τ : CutFace T, ∃ M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)),
        Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
        ∀ (u : GraphVertex g),
          let θ := fun e=>effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e
          let A := effectivePhysicalLink g u h
          let W := fun t=>effectiveWeightedLink A (effectivePhysicalArrivalRatio g u θ t)
              (effectivePhysicalRimRatio g u θ t)
          Continuous (fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t)) ∧
          (∀ t i j, |W t i j-A i j|≤3000*X^3*ζ*A i j) ∧
          (∀ t, ‖effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t)‖≤8) ∧
          ‖effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) A‖≤8 ∧
          ∀ t j, columnAbs (W t) j≤8 := by
  filter_upwards [effective_native_phase_family_of_strong_prefix ha haε hv hvε,
    native_moving_stripe_jet_feasible v hv hvε,eventually_ge_atTop (12:ℕ)] with N hPhase hFeas hN
  intro r i g hg h ζ X T hw C
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  obtain ⟨hh1,hX,hInv,_,_,_,hLarge,_,_⟩ := hFeas i hi
  have hh : 0<h := zero_lt_one.trans_le hh1
  have hX₀ : 0≤X := zero_le_one.trans hX
  have hζ : 0≤ζ := (one_div_nonneg.mpr hh.le).trans hInv
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    unfold h
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨τ,M,hM,hC,hClose⟩ := hPhase r i g hg
  refine ⟨τ,M,hM,?_⟩
  intro u θ A W₁
  let W := fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W₁ t)
  let ε := 1000*X^3*ζ
  have hε : 0≤ε := by unfold ε; positivity
  have hε₁ : ε≤1 := by unfold ε; nlinarith only [hLarge,mul_nonneg (pow_nonneg hX₀ 3) hζ]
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
  have hCap : (Δ:ℝ)*h⁻¹≤2 := by
    have hF := Nat.floor_le (show 0≤2*h by positivity)
    exact (mul_le_mul_of_nonneg_right hF (inv_nonneg.mpr hh.le)).trans_eq
      (by rw [mul_assoc,mul_inv_cancel₀ hh.ne',mul_one])
  let x := effectivePhysicalArrivalRatio g u θ
  let y := effectivePhysicalRimRatio g u θ
  have hXr (t : ℝ) (i j : effectivePhysicalSpoke g u) : |x t i j-1|≤ε := hClose j.val t
  have hYr := effective_physical_rim_ratio_close g u θ hε hClose
  have hAc : Continuous (fun t=>effectiveWeightedLink A (x t) (y t)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_const.mul (hC j.val)).mul (effective_physical_rim_ratio_continuous g u θ hC i j)
  have hWc : Continuous W := (effective_matrix_clm_continuous (I:=effectivePhysicalSpoke g u)).comp hAc
  have hBpos := effective_physical_link_nonneg g u hh.le
  have hRows := effective_physical_link_rows g T hw hPool hSort hBounds hΔ h hh.le u
  have hRows₂ : (∀ i,rowAbs A i≤2) ∧ (∀ j,columnAbs A j≤2) := by
    constructor
    · intro i
      unfold rowAbs
      have Habs (j : effectivePhysicalSpoke g u) : |A i j|=A i j := abs_of_nonneg (hBpos i j)
      simp_rw [Habs]
      exact (hRows.1 i).trans hCap
    · intro j
      unfold columnAbs
      have Habs (i : effectivePhysicalSpoke g u) : |A i j|=A i j := abs_of_nonneg (hBpos i j)
      simp_rw [Habs]
      exact (hRows.2 j).trans hCap
  have hWcap (t : ℝ) : ‖W t‖≤8 := by
    have H := effective_physical_weighted_bounds g T hw hPool hSort hBounds hΔ h hh u
      (x t) (y t) hε hε₁ (hXr t) (hYr t)
    have H' : (1+3*ε)*((Δ:ℝ)*h⁻¹)≤8 := by
      have Hr : 1+3*ε≤4 := by linarith only [hε₁]
      exact (mul_le_mul Hr hCap (by positivity) (by norm_num)).trans_eq (by norm_num)
    apply signed_operator_absolute_row_column _ (by norm_num)
    · rw [show W t=effectiveMatrixCLM (effectiveWeightedLink A (x t) (y t)) by rfl]
      simp only [effective_euclidean_matrix_entry]
      exact fun i=>(H.1 i).trans H'
    · rw [show W t=effectiveMatrixCLM (effectiveWeightedLink A (x t) (y t)) by rfl]
      simp only [effective_euclidean_matrix_entry]
      exact fun j=>(H.2.1 j).trans H'

  refine ⟨hWc,?_ ,hWcap,?_,?_⟩
  · intro t i j
    change |A i j*x t i j*y t i j-A i j|≤_
    convert effective_weighted_link_entry_relative (hBpos i j) hε hε₁ (hXr t i j) (hYr t i j) using 1
    unfold ε
    ring
  · apply signed_operator_absolute_row_column _ (by norm_num)
    · simp only [effective_euclidean_matrix_entry]
      exact fun i=>(hRows₂.1 i).trans (by norm_num)
    · simp only [effective_euclidean_matrix_entry]
      exact fun j=>(hRows₂.2 j).trans (by norm_num)
  · intro t j
    have H := effective_physical_weighted_bounds g T hw hPool hSort hBounds hΔ h hh u
      (x t) (y t) hε hε₁ (hXr t) (hYr t)
    exact (H.2.1 j).trans ((mul_le_mul (by linarith only [hε₁] : 1+3*ε≤4) hCap
      (by positivity) (by norm_num)).trans_eq (by norm_num))

#print axioms effective_native_signed_tail_calibration
end
end JSP960.TrueFourCycle
