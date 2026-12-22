module

public import TrueFourCycleEffectiveRelativeCoreActualHitLog
public import TrueFourCycleEffectiveRelativeCorePhysicalDefect
public import TrueFourCycleEffectiveRelativeCoreOldOmit
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 3000000 in
theorem effective_core_physical_inputs {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let ζ := nativeDegreeMovingStripe N i
      let X := (N:ℝ)^v
      let A := physicalCompleteOffers N
      let T := liveProposals A g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let C := physicalCatalog g T hw
      (∀ e,((C.offers e).card:ℝ)≤2*h) ∧
      (∀ s∈Set.Icc 0 (degreeGateNormHorizon h),
        ‖NormedSpace.exp ((-s) • physicalTransition g T hw h)‖≤X) ∧
      ∃ K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ),
        Tendsto C.depthMap atTop (𝓝 K) ∧
        ∀ s∈Set.Ico 0 (degreeGateNormHorizon h), ∀ e,
          let t := degreeGateTime h s
          let J := extendMap K
          (∀ q∈C.offers e,
            let W := (Real.exp (2*s)/h)*effectiveCoreTriangleWeight C J e q t
            |W|≤2/h ∧ |W-h⁻¹|≤2200*X^3*ζ/h) ∧
          (8*degreeGateNormHorizon h/h≤1/4 →
            ∀ q, effectiveRowPresentHit C J e q t≤1/4 ∧
              0<C.survive J e t ∧ 0<C.omit J e q t ∧
              |C.omit J e q t|≤4*Real.exp (-s)) := by
  filter_upwards [effective_core_actual_original_weights ha haε hv hvε,
    effective_core_actual_old_hit_log ha haε hv hvε,degree_gate_actual_prefix_semigroup ha hv haε,
    native_moving_stripe_jet_feasible v hv hvε,eventually_ge_atTop (12:ℕ)] with N hW hL hSem hFeas hN
  intro r i g hg h ζ X A T hw C
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  have hh : 0<h := zero_lt_one.trans_le (native_moving_stripe_pointwise N hN i hi).1
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    unfold h
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨_,hX,hInv,_,hζ,_hR,hzLarge,_,_⟩ := hFeas i hi
  have hζ₀ : 0≤ζ := (one_div_pos.mpr hh).le.trans hInv
  have hLogHalf : 500*X^3*ζ≤1/2 := by
    nlinarith only [hzLarge,mul_nonneg (pow_nonneg (show 0≤X by linarith only [hX]) 3) hζ₀]
  have hRows (e : CutEdge g) : ((C.offers e).card:ℝ)≤2*h := by
    have Hr := degree_gate_true_moving_live_rows N r i a g hg e
    rw [←hEq,←degree_gate_physical_offers_card_exact g T hw e] at Hr
    change |((C.offers e).card:ℝ)-h|≤ζ*h at Hr
    have hδ := mul_le_mul_of_nonneg_right hζ hh.le
    linarith only [(abs_le.mp Hr).2,hδ]
  obtain ⟨_,_,⟨e₀,he₀⟩,_⟩ := JSP960.BookPrivateCavity.SameM.t4_actual_good_rows N hN a i g hg.1
  have hOp : ∀ s∈Set.Icc 0 (degreeGateNormHorizon h),‖NormedSpace.exp ((-s) • physicalTransition g T hw h)‖≤X := by
    simpa only [←hEq] using hSem i hi g hg.1 ⟨e₀,he₀⟩
  obtain ⟨K,hK,hWeight⟩ := hW r i g hg
  obtain ⟨K',hK',hLogs⟩ := hL r i g hg
  have Heq : K'=K := tendsto_nhds_unique hK' hK
  subst K'
  refine ⟨hRows,hOp,K,hK,?_⟩
  intro s hs e t J
  constructor
  · intro q hq
    obtain ⟨hleft,hright⟩ := degree_gate_physical_catalog_incident g T hw e q hq
    simpa only [one_div] using hWeight s hs e q hq hleft hright
  · intro hCap q
    obtain ⟨hLog,hHit⟩ := hLogs s hs e
    have hFour (q : CutFace T) (hq : q∈C.offers e) : degreeGateNormalHit K h e q s≤1/4 :=
      (le_abs_self _).trans (((hHit q hq).2).trans hCap)
    have hSlot : effectiveRowPresentHit C J e q t≤1/4 := by
      by_cases he : q∈C.offers e
      · rw [effectiveRowPresentHit,ite_eq_left he]
        exact hFour q he
      · rw [effectiveRowPresentHit,ite_eq_right he]
        norm_num
    exact ⟨hSlot,effective_core_old_omitted_cap C K h s e q hFour (hLog.trans hLogHalf)⟩

#print axioms effective_core_physical_inputs
end
end JSP960.TrueFourCycle
