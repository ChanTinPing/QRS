module

public import TrueFourCycleEffectivePhaseUnsignedArmSum
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Real Finset Filter Set
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 1500000 in
theorem effective_native_anchor_unsigned_shifted {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g, degreeGateStrongPrefix N r a i g →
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
          (∀ t x y, |W t x y|≤4/h) ∧
          ∀ α S : ℝ, 0≤S → S≤degreeGateNormHorizon h → ∀ K : ℕ,
          (∀ x,rowAbs (effectivePositivePhaseArmSum (fun t=>W (α+t)) S K) x≤2*Real.exp S) ∧
            ∀ y,columnAbs (effectivePositivePhaseArmSum (fun t=>W (α+t)) S K) y≤2*Real.exp S := by
  obtain ⟨η,hη,hCaps⟩ := effective_native_anchor_positive_caps ha haε hv hvε
  obtain ⟨_,_,hBudget⟩ := effective_duhamel_eventual_log_budget hη (H:=1) (by norm_num)
  filter_upwards [hCaps,tendsto_natCast_atTop_atTop.eventually hBudget,eventually_ge_atTop (12:ℕ)]
    with N hCap hBudgetN hN
  intro r i g hg h T hw C
  obtain ⟨τ,M,hM,hW⟩ := hCap r i g hg
  refine ⟨τ,M,hM,?_⟩
  intro u θ W
  obtain ⟨hR,hC,hEntry⟩ := hW u
  refine ⟨hEntry,?_⟩
  intro α S hS hEnd K
  have hN3 : (3:ℝ)≤N := by exact_mod_cast (show 3≤N by omega)
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  obtain ⟨hD1,hD2,_,_,_⟩ := native_moving_stripe_pointwise N hN i hi
  have hh : 0<h := zero_lt_one.trans_le hD1
  have hSlog : S≤Real.log N := hEnd.trans (effective_anchor_horizon_log hN3 hh hD2)
  let δ := (N:ℝ)^(-η)
  have hδ : 0≤δ := by unfold δ; positivity
  have hTiny := (hBudgetN S δ hS (by simpa using hSlog) hδ le_rfl).2
  have hθ (e) : Continuous (θ e) := effective_cavity_phase_ratio_continuous C τ M h _ e
  have hCont : Continuous W := by
    apply continuous_pi
    intro x
    apply continuous_pi
    intro y
    exact (continuous_const.mul (hθ y.1)).mul (effective_physical_rim_ratio_continuous g u θ hθ x y)
  exact effective_phase_pos_arm_small_error _ (hCont.comp (continuous_const.add continuous_id))
    hδ hS (by simpa only [mul_comm] using hTiny) (fun t=>hR (α+t)) (fun t=>hC (α+t)) K

#print axioms effective_native_anchor_unsigned_shifted
end
end JSP960.TrueFourCycle
