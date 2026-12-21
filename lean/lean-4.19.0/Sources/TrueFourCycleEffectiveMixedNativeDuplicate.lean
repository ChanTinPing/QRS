module

public import TrueFourCycleEffectiveMixedNativeDuplicateChart
public import TrueFourCycleEffectiveMixedDuplicateFinite
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 2000000 in
theorem effective_native_mixed_duplicate_finite_occupied {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ K : ℕ, ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ b∈T,Eligible g b := fun _ hb=>(mem_filter.mp hb).2
      let C := physicalCatalog g T hw
      ∃ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
        Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
        ∀ u : GraphVertex g,
        let S := degreeGateNormHorizon h
        let θ := fun e=>effectiveCavityPhaseRatio C τ M h S e
        let W := fun t=>effectiveWeightedLink (effectivePhysicalLink g u h)
          (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)
        let F := fun t=> -(effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t))
        let Mask := fun x y=>h*effectivePhysicalLink g u h x y
        ∀ U V, 0≤U → 0≤V → U≤S → V≤S → ∀ n : ℕ,
        let E := U^(K+1)/((K+1).factorial:ℝ)+V^(K+1)/((K+1).factorial:ℝ)
        (∑ k ∈ range n,(effectiveMixedDuplicateScore F W W Mask K k U V true +
            effectiveMixedDuplicateScore F W W Mask K k U V false)) ≤
          64*(1+((K+1:ℕ):ℝ)*10^(K+1:ℕ))*(E+1)*U*V*Real.exp (U+V) +
          ∑ k∈range n,if K+1≤k+1 then 0 else effectiveMixedDuplicateScore F W W Mask K k U V false := by
  obtain ⟨K,η,hη,hData⟩ := effective_native_mixed_duplicate_chart ha haε hv hvε
  refine ⟨K,?_⟩
  filter_upwards [hData,eventually_ge_atTop (12:ℕ)] with N hDataN hN
  intro r i g hg h T hw C
  obtain ⟨τ,M,hM,hUse⟩ := hDataN r i g hg
  refine ⟨τ,M,hM,?_⟩
  intro u S θ W F Mask U V hU hV hUS hVS n E
  obtain ⟨hW,hF,hEnt,hFrow,hWrow,hFlat,hMask,hMass,hNum⟩ := hUse u
  letI := effective_physical_spoke_nonempty g u
  let p := 1+(N:ℝ)^(-η)
  let c := 1+((K+1:ℕ):ℝ)*10^(K+1:ℕ)
  let cR := (Fintype.card (effectivePhysicalSpoke g u):ℝ)
  let d := c*cR⁻¹
  have hc : 0≤c := by unfold c; positivity
  have hcR : 0 < cR := by unfold cR; exact_mod_cast Fintype.card_pos
  have hd : 0≤d := mul_nonneg hc (inv_nonneg.mpr hcR.le)
  have hp : 1≤p := by unfold p; exact le_add_of_nonneg_right (by positivity)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hp₂ : p≤2 := by
    have h := Real.rpow_le_rpow_of_exponent_le hN1 (show -η≤0 by linarith)
    rw [Real.rpow_zero] at h
    unfold p
    linarith
  have hh : 0<h := zero_lt_one.trans_le (native_moving_stripe_pointwise N hN i hg.1.1.1.1).1
  have hFlatF : ∀ ts : List ℝ,ts.length=K+1 → ∀ x y,
      |(ts.map (fun t=>effectiveOperatorMatrix (F t))).prod x y|≤d := by
    intro ts ht x y
    unfold F
    rw [effective_negated_word_abs]
    simpa only [effective_operator_matrix_clm] using hFlat ts ht x y
  obtain ⟨hLog,hSmall⟩ := hNum U V hU hV hUS hVS
  have hApply := effective_mixed_duplicate_finite_occupied F hF W hW K n hp hd
    (show 0≤4/h by positivity) hU hV hLog hSmall hFrow hFlatF hFlat
    (fun t x y=>(hEnt t x y).1) (fun t x y=>(hEnt t x y).2)
    (fun t=>(hWrow t).1) (fun t=>(hWrow t).2) Mask (fun x y=>(hMask x y).1)
    (fun x y=>(hMask x y).2)
  refine hApply.trans ?_
  let B := 2*((∑ x,∑ y,Mask x y)*d)*Real.exp (U+V)
  have hMass' : (∑ x,∑ y,Mask x y)*d≤(2*h)*c := by
    have h' := mul_le_mul_of_nonneg_right hMass hd
    refine h'.trans_eq ?_
    unfold d
    field_simp [hcR.ne']; ring
  have hB : 0≤B := by
    have hS : 0≤∑ x,∑ y,Mask x y := Finset.sum_nonneg fun x _=>Finset.sum_nonneg fun y _=>(hMask x y).1
    unfold B
    positivity
  have hBmax : B≤(4*h)*c*Real.exp (U+V) := by
    unfold B
    calc
      _ ≤ 2*((2*h)*c)*Real.exp (U+V) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMass' (by norm_num)) (Real.exp_pos _).le
      _ = _ := by ring
  have hE : 0≤E := by unfold E; positivity
  change 2*(B*E+B)*(4/h*p*U*V)+_≤_
  apply add_le_add_right
  calc
    2*(B*E+B)*(4/h*p*U*V) = 2*B*(E+1)*(4/h*p*U*V) := by ring
    _ ≤ 2*((4*h)*c*Real.exp (U+V))*(E+1)*(4/h*2*U*V) := by gcongr
    _ = _ := by unfold c; field_simp [hh.ne']; ring

#print axioms effective_native_mixed_duplicate_finite_occupied
end
end JSP960.TrueFourCycle

