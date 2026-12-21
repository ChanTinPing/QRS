module

public import TrueFourCycleEffectiveSignedResourceNativeWeight
public import TrueFourCycleEffectiveSignedResourceFlow
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set NormedSpace JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 5100000 in
/-- Actual edge-resource evolution for the differentiated positive gate product.
This uses the whole physical triangular incidence matrix, not a single star. -/
theorem effective_resource_native_signed_flow {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g,degreeGateStrongPrefix N r a i g →
      let D := sharedBFLD N i
      let R := degreeGateNormHorizon D
      let X := (N:ℝ)^v
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let C := physicalCatalog g T hw
      ∃ K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ),
        Tendsto C.depthMap atTop (𝓝 K) ∧
          let W := fun s=>effectiveMatrixCLM (I:=CutEdge g)
            (effectiveResourceWeightedMatrix g T hw D (effectiveResourceClampedWeight C K D) s)
          ∀ (right : Bool) (α β : ℝ),0≤α→α≤β→β≤R→
            effectiveTwoMarginals (effectiveOrderedEvolution right α W β) (2*X) := by
  have hΓ : 0<canonicalBFLGamma := by norm_num [canonicalBFLGamma,canonicalBFLM]
  have hPow : v*(5:ℝ)<canonicalBFLGamma := by linarith only [hΓ,hvε]
  filter_upwards [effective_resource_native_weight ha haε hv hvε,
    degree_gate_actual_prefix_semigroup ha hv haε,
    effective_core_physical_numbers hv hvε,
    native_moving_stripe_uniform_small v 8800 (1/4) 5 (by norm_num) (by norm_num)
      (by exact_mod_cast hPow),eventually_ge_atTop (12:ℕ)] with N hW hFixed hNum hSmall hN
  intro r i g hg D R X T hw C
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  let ζ := nativeDegreeMovingStripe N i
  let δ := 2200*X^3*ζ
  obtain ⟨hh,hX,hR,hRX,hδ,_,_,_⟩ := hNum i hi
  obtain ⟨_,_,_,hLow,_⟩ := native_moving_stripe_pointwise N hN i hi
  have hζ : 0≤ζ := (one_div_nonneg.mpr (Real.sqrt_nonneg D)).trans hLow
  have hX₀ : 0≤X := zero_le_one.trans hX
  have hEq : D=wheelCutDensity N (lowerCommonM₀ N) i := by
    unfold D
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hCard (e : CutEdge g) : ((edgeHitChoices T e.val).card:ℝ)/D≤2 := by
    have hRow := (abs_le.mp (hg.1.1.1.2.2 e.val e.property)).2
    rw [←hEq] at hRow
    have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hη1 : (N:ℝ)^(-a)≤1 := by
      rw [←Real.rpow_zero (N:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    exact (div_le_iff₀ hh).mpr (by linarith only [hRow,mul_le_mul_of_nonneg_right hη1 hh.le])
  obtain ⟨_,_,⟨e₀,he₀⟩,_⟩ := t4_actual_good_rows N hN a i g hg.1
  let e : CutEdge g := ⟨e₀,he₀⟩
  obtain ⟨K,hK,hC,hBand⟩ := hW r i g hg
  refine ⟨K,hK,?_⟩
  intro W right α β hα hαβ hβ
  have hΔ : β-α≤X := (sub_le_self β hα).trans (hβ.trans hRX)
  have hFix (t : ℝ) (ht : t∈Set.Icc 0 (β-α)) :
      ‖exp ℝ ((-t) • physicalTransition g T hw D)‖≤X := by
    have hWindow : t≤R := ht.2.trans ((sub_le_self β hα).trans hβ)
    change t≤degreeGateNormHorizon D at hWindow
    rw [hEq] at hWindow
    have H := hFixed i hi g hg.1 e t ⟨ht.1,hWindow⟩
    rwa [←hEq] at H
  have hOut := effective_resource_weighted_flow g T hw hh (R:=2) (P:=X) (δ:=δ)
    (by norm_num) hδ hX₀ hαβ hCard hFix (effectiveResourceClampedWeight C K D) hC hBand
    right β ⟨hαβ,le_rfl⟩
  have hBudget : (X*(2*2*δ))*(β-α)≤Real.log 2 := by
    calc
      _ ≤ (X*(2*2*δ))*X := mul_le_mul_of_nonneg_left hΔ (by positivity)
      _ = 8800*X^5*ζ := by unfold δ; ring
      _ ≤ 8800*X^5*(ζ+1/√D) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
      _ ≤ 1/4 := hSmall i hi
      _ ≤ _ := (show (1/4:ℝ)≤0.6931471803 by norm_num).trans Real.log_two_gt_d9.le
  have hB : X*Real.exp ((X*(2*2*δ))*(β-α))≤2*X :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hBudget) hX₀).trans_eq (by
      rw [Real.exp_log (by norm_num : (0:ℝ)<2),mul_comm])
  exact ⟨fun j=>(hOut.1 j).trans hB,fun j=>(hOut.2 j).trans hB⟩

#print axioms effective_resource_native_signed_flow
end
end JSP960.TrueFourCycle
