module

public import TrueFourCycleEffectiveSignedPrefixPhysicalRight
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 900000 in
theorem effective_native_signed_right_closing {N r i : ℕ} {a : ℝ}
    (hN : 12≤N) (ha : 0<a) (g : Graph) (hg : degreeGateStrongPrefix N r a i g)
    (u : GraphVertex g) (k : ℕ) {c P α β Q : ℝ}
    (hα : 0≤α) (hαβ : α≤β) (hc : 0≤c) (hP0 : 0≤P) (hQ0 : 0≤Q)
    (H : Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ)
    (hQ : ∀ j,rowAbs H j≤Q) :
    let h := sharedBFLD N i
    let T := liveProposals (physicalCompleteOffers N) g
    let hw : ∀ p∈T,Eligible g p := fun _ hp=>(mem_filter.mp hp).2
    let C := physicalCatalog g T hw
    ∀ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
      let S := degreeGateNormHorizon h
      let θ := fun e=>effectiveCavityPhaseRatio C τ M h S e
      let W := fun t=>effectiveWeightedLink (effectivePhysicalLink g u h) (effectivePhysicalArrivalRatio g u θ t)
        (effectivePhysicalRimRatio g u θ t)
      let F := fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t)
      β≤S →
      (∀ t x y, |W t x y|≤4/h) →
      (∀ ts : List ℝ, ts.length=k+1 → ∀ x y, |(ts.map W).prod x y|≤
        c*(Fintype.card (effectivePhysicalSpoke g u):ℝ)⁻¹) →
      (∀ t∈Icc α β,effectiveTwoMarginals (effectiveOrderedEvolution true α F t) P) →
      let E := effectiveOrderedEvolution true α F
      let R := effectiveOperatorMatrix (E β -
        ∑ l ∈ Finset.range (k+1), orderedLinkDyson true α F (fun _=>E α) l β)
      (∑ x,∑ y,(h*effectivePhysicalLink g u h x y)*|(H*R) x y|) ≤
        (2*h)*c*((β-α)^(k+1)/((k+1).factorial:ℝ))*P*Q := by
  intro h T hw C τ M S θ W F hβ hEntry hFlat hP E R
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  have hh : 0<h := zero_lt_one.trans_le (native_moving_stripe_pointwise N hN i hi).1
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    unfold h
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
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
  have hθ (e) : Continuous (θ e) := effective_cavity_phase_ratio_continuous C τ M h S e
  have hW : Continuous W := by
    apply continuous_pi
    intro x
    apply continuous_pi
    intro y
    exact (continuous_const.mul (hθ y.1)).mul (effective_physical_rim_ratio_continuous g u θ hθ x y)
  have hF : Continuous F := effective_matrix_clm_continuous.comp hW
  let Cb := (Fintype.card (effectivePhysicalSpoke g u):ℝ)*(4/h)
  have hCb : 0≤Cb := by unfold Cb; positivity
  have hFb (t) : ‖F t‖≤Cb := by
    apply signed_operator_absolute_row_column (F t) hCb
    · intro x
      change rowAbs (effectiveOperatorMatrix (effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t))) x ≤ _
      rw [effective_operator_matrix_clm]
      unfold rowAbs Cb
      simpa using (Finset.sum_le_sum (s:=univ) (fun y _=>hEntry t x y))
    · intro y
      change columnAbs (effectiveOperatorMatrix (effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t))) y ≤ _
      rw [effective_operator_matrix_clm]
      unfold columnAbs Cb
      simpa using (Finset.sum_le_sum (s:=univ) (fun x _=>hEntry t x y))
  have hFlatF : ∀ ts : List ℝ, ts.length=k+1 → ∀ x y,
      |(ts.map (fun t=>effectiveOperatorMatrix (F t))).prod x y|≤
        c*(Fintype.card (effectivePhysicalSpoke g u):ℝ)⁻¹ := by
    intro ts ht x y
    have hEqF : (fun t=>effectiveOperatorMatrix (F t))=W :=
      funext fun t=>effective_operator_matrix_clm (W t)
    rw [hEqF]
    exact hFlat ts ht x y
  have hOut := effective_physical_signed_right_prefix_closing g T hw hPool hSort hBounds hΔ h hh u
    F hF hCb hFb k hα hαβ hβ hc hP0 hQ0 H hFlatF (fun t ht=>(hP t ht).1) hQ
  refine hOut.trans ?_
  have hDle : (Δ:ℝ)≤2*h := Nat.floor_le (by positivity)
  have hVol : 0≤(β-α)^(k+1)/((k+1).factorial:ℝ) := div_nonneg
    (pow_nonneg (sub_nonneg.mpr hαβ) _) (by positivity)
  gcongr

#print axioms effective_native_signed_right_closing
end
end JSP960.TrueFourCycle

