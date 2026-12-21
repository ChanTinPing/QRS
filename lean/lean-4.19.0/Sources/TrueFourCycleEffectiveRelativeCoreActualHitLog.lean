module

public import TrueFourCycleEffectiveRelativeCoreActualBaseline
public import TrueFourCycleEffectiveRelativeCoreGatedWeight
public import TrueFourCycleEffectiveCavityPhaseRatio
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMovingBaselineActual
public import TerminalDegreeNativeMovingStripeFeasible
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 2500000 in
theorem effective_core_actual_old_hit_log {a v : ℝ}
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
      ∃ K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ),
        Tendsto C.depthMap atTop (𝓝 K) ∧
        ∀ s∈Set.Ico 0 (degreeGateNormHorizon h), ∀ e,
          |C.degreeGateNormalLog K h e s|≤500*X^3*ζ ∧
          ∀ q, q∈C.offers e →
            0≤degreeGateNormalHit K h e q s ∧
            |degreeGateNormalHit K h e q s|≤8*degreeGateNormHorizon h/h := by
  filter_upwards [degree_gate_moving_actual_baseline ha hv haε,
    native_moving_stripe_jet_feasible v hv hvε,eventually_ge_atTop (12:ℕ)] with N hBase hFeas hN
  intro r i g hg h ζ X A T hw C
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  have hh : 0<h := zero_lt_one.trans_le (native_moving_stripe_pointwise N hN i hi).1
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    unfold h
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨_,hX,hInv,_,hz,hR,hzLarge,hzSmall,_⟩ := hFeas i hi
  change 1≤X at hX
  change ζ≤1 at hz
  change 2200*X^3*ζ≤1 at hzLarge
  obtain ⟨t,ht⟩ := degree_gate_t4_good_nonempty N hN a ha i g hg.1
  let τ : CutFace T := ⟨t,ht⟩
  obtain ⟨M,hM⟩ := degree_gate_parameter_vector_limit C τ
  have hBase' := hBase r i g hg X ζ hX (by simpa only [←hEq] using hR) le_rfl hz le_rfl
    (by simpa only [←hEq] using hInv) hzSmall τ M hM
  obtain ⟨K,hK⟩ := depthMap_exists_limit C (show 0≤((Fintype.card (CutFace T):ℕ):ℝ) by positivity)
    (fun e=>by exact_mod_cast Finset.card_le_univ (C.offers e))
  refine ⟨K,hK,?_⟩
  intro s hs e
  have ht : degreeGateTime h s∈Set.Ico 0 1 := by
    rcases hs.1.eq_or_lt with hzero | hpos
    · rw [←hzero,degree_gate_normal_time_zero]
      exact ⟨le_rfl,zero_lt_one⟩
    · exact Set.Ioo_subset_Ico_self (degree_gate_normal_time_interval h s hh ⟨hpos,hs.2⟩)
  have hs' : s∈Set.Icc 0 s := ⟨hs.1,le_rfl⟩
  letI : Fact (ENNReal.ofReal (0:ℝ)≤1) := ⟨by simp⟩
  have hPlainAt (b : ℝ≥0∞) (hb : b=0) [Fact (b≤1)] :
      Tendsto (C.degreeGateDepthMap τ b) atTop (𝓝 K) := by
    subst b
    exact effective_gate_zero_depthmap_converges_to_plain C τ K hK
  have hPlain := hPlainAt (ENNReal.ofReal (0:ℝ)) ENNReal.ofReal_zero
  have h0 : (0:ℝ)∈Set.Icc 0 1 := by norm_num
  have hTime : degreeGateWindowClamp s s=s := by
    unfold degreeGateWindowClamp
    rw [max_eq_right hs.1,min_self]
  have hP := hBase' s hs.1 (by simpa only [←hEq] using hs.2) 0 h0
  have hLog := hP.1 s hs' e
  have hHit (q : CutFace T) (hq : q∈C.offers e) := (hP.2 s hs' e q hq).1
  simp only [←hEq] at hLog hHit
  unfold Catalog.degreeGateParameterClampedLog at hLog
  rw [hTime,degree_gate_parameter_normal_log_value C τ M hM 0 h0 K hPlain e h s ht] at hLog
  refine ⟨hLog,?_⟩
  intro q hq
  have hBound := hHit q hq
  unfold degreeGateParameterClampedHit at hBound
  rw [hTime,degree_gate_parameter_normal_hit_value C τ M hM 0 h0 K hPlain e q h s ⟨ht.1,ht.2.le⟩] at hBound
  exact ⟨hBound.1,hBound.2.1⟩

#print axioms effective_core_actual_old_hit_log
end
end JSP960.TrueFourCycle
