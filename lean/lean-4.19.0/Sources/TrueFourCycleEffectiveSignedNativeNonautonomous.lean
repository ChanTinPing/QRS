module

public import TrueFourCycleEffectiveSignedNativeFixedSemigroup
public import TrueFourCycleEffectiveSignedPolylogPower
public import TrueFourCycleEffectiveSignedPropagatorDifference
public import TrueFourCycleEffectiveSignedPerturbMatrix
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 4100000 in
theorem effective_native_signed_nonauto {a v : ℝ}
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
        ∀ (u : GraphVertex g) (right : Bool) (α β : ℝ), 0≤α → α≤β → β≤degreeGateNormHorizon h →
          let θ := fun e=>effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e
          let B := effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (effectivePhysicalLink g u h)
          let W := fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u)
            (effectiveWeightedLink (effectivePhysicalLink g u h) (effectivePhysicalArrivalRatio g u θ t)
              (effectivePhysicalRimRatio g u θ t))
          let E := effectiveOrderedEvolution right α W β
          effectiveTwoMarginals E (2*X) ∧
            effectiveTwoMarginals (E-NormedSpace.exp ((-(β-α)) • B))
              (12000*X^5*ζ*(β-α)) := by
  obtain ⟨J,hFixed⟩ := effective_native_anchor_fixed_semigroup ha haε hv hvε
  have hΓ : 0<canonicalBFLGamma := by norm_num [canonicalBFLGamma,canonicalBFLM]
  have hPow : v*(5:ℝ)<canonicalBFLGamma := by linarith only [hΓ,hvε]
  filter_upwards [hFixed,effective_signed_polylog_below_power J hv,
    effective_native_phase_family_of_strong_prefix ha haε hv hvε,
    native_moving_stripe_jet_feasible v hv hvε,
    native_moving_stripe_uniform_small v 6000 (1/4) 5 (by norm_num) (by norm_num) (by exact_mod_cast hPow),
    eventually_ge_atTop (12:ℕ)] with N hS hPoly hPhase hFeas hSmall hN
  intro r i g hg h ζ X T hw C
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  obtain ⟨hh1,hX,hInv,_,_,hRX,hLarge,_,_⟩ := hFeas i hi
  have hh : 0<h := zero_lt_one.trans_le hh1
  have hX₀ : 0≤X := zero_le_one.trans hX
  have hζ : 0≤ζ := (one_div_nonneg.mpr hh.le).trans hInv
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    unfold h
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨τ,M,hM,hC,hClose⟩ := hPhase r i g hg
  refine ⟨τ,M,hM,?_⟩
  intro u right α β hα hαβ hβ θ B W E
  let ε := 1000*X^3*ζ
  let δ := 6*ε
  have hε : 0≤ε := by unfold ε; positivity
  have hε₁ : ε≤1 := by unfold ε; nlinarith only [hLarge,mul_nonneg (pow_nonneg hX₀ 3) hζ]
  have hδ : 0≤δ := by unfold δ; positivity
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
  let A := effectivePhysicalLink g u h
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
  have hErr (t : ℝ) (_ : t∈Set.Icc α β) : effectiveTwoMarginals (W t-B) δ := by
    have H : effectiveOperatorMatrix (W t-B)=effectiveWeightedLink A (x t) (y t)-A := by
      change effectiveOperatorMatrix (effectiveMatrixCLM (effectiveWeightedLink A (x t) (y t))-effectiveMatrixCLM A)=_
      rw [←map_sub,effective_operator_matrix_clm]
    unfold effectiveTwoMarginals
    rw [H]
    have HB := effective_singleton_weight_both_error A (x t) (y t) hε hε₁ hBpos hRows₂.1 hRows₂.2 (hXr t) (hYr t)
    have Hδ : 3*ε*2=δ := by unfold δ; ring
    unfold effectiveWeightedLink
    simpa only [Hδ] using HB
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
  have hfix (t : ℝ) (ht : t∈Set.Icc 0 (β-α)) : effectiveTwoMarginals (NormedSpace.exp ((-t) • B)) X := by
    have H := hS r i g hg u t ht.1 (ht.2.trans ((sub_le_self β hα).trans hβ))
    exact ⟨fun j=>(H.1 j).trans hPoly,fun j=>(H.2 j).trans hPoly⟩
  have hSmall' : (X*δ)*(β-α)≤Real.log 2 := by
    have H : β-α≤X := (sub_le_self β hα).trans (hβ.trans hRX)
    calc
      _ ≤ (X*δ)*X := mul_le_mul_of_nonneg_left H (by positivity)
      _ = 6000*X^5*ζ := by unfold δ ε; ring
      _ ≤ 6000*X^5*(ζ+1/√h) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
      _ ≤ 1/4 := hSmall i hi
      _ ≤ _ := (show (1/4:ℝ)≤0.6931471803 by norm_num).trans Real.log_two_gt_d9.le
  have hPass := effective_signed_propagator_both B W hWc (by norm_num) hWcap hX₀ hδ hαβ
    hfix hErr right β ⟨hαβ,le_rfl⟩
  have hBound := effective_signed_volterra_mul_exp_margin hX₀ hδ (le_rfl : β≤β) hSmall'
  have hDiff := effective_signed_propagator_difference_both B W hWc (by norm_num) hWcap hX₀ hδ hαβ
    hfix hErr hSmall' right β ⟨hαβ,le_rfl⟩
  refine ⟨⟨fun i=>(hPass.1 i).trans hBound,fun j=>(hPass.2 j).trans hBound⟩,?_⟩
  convert hDiff using 1
  unfold δ ε
  ring

#print axioms effective_native_signed_nonauto
end
end JSP960.TrueFourCycle
