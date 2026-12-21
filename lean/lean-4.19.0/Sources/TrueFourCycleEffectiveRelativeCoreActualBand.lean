module

public import TrueFourCycleEffectiveRelativeCoreCommonMarginal
public import TrueFourCycleEffectiveRelativeCoreNativeOutside
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set MeasureTheory JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.FirstMoment
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 2000000 in
theorem effective_core_actual_common_band {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let R := degreeGateNormHorizon h
      let os := suffixCatalog (physicalCompleteOffers N) g
      let hw : ∀ q∈os.toFinset,Eligible g q := fun q hq=>suffixCatalog_eligible _ _ q hq
      let C := physicalCatalog g os.toFinset hw
      ∀ (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)),
        Tendsto C.depthMap atTop (𝓝 K) →
        ∀ e s,s∈Set.Icc 0 R →
          let t := degreeGateTime h s
          let m := C.survive (extendMap K) e t
          Real.exp (-s)/2≤ m ∧ m≤2*Real.exp (-s) := by
  filter_upwards [effective_core_actual_old_hit_log ha haε hv hvε,
    effective_core_physical_numbers hv hvε,native_moving_stripe_jet_feasible v hv hvε] with N hWin hNum hFeas
  intro r i g hg h R os hw C
  let T := liveProposals (physicalCompleteOffers N) g
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  obtain ⟨hh,_,_,_,_,_,_,hCap⟩ := hNum i hi
  have hR : 0<R := degree_gate_normal_horizon_pos h hh
  have hHalf : 500*((N:ℝ)^v)^3*nativeDegreeMovingStripe N i≤1/2 := by
    have h := (hFeas i hi).2.2.2.2.2.2.1
    have hζ : 0≤nativeDegreeMovingStripe N i := (one_div_nonneg.mpr hh.le).trans (hFeas i hi).2.2.1
    nlinarith only [h,mul_nonneg (pow_nonneg (Real.rpow_nonneg (by positivity) v) 3) hζ]
  have H (Q : Finset Offer) (hq : Q=T) (hQ : ∀ q∈Q,Eligible g q) :
      let P := physicalCatalog g Q hQ
      ∀ (K : C(ClockWindow,(CutEdge g×CutFace Q)→ℝ)),
        Tendsto P.depthMap atTop (𝓝 K) → ∀ e s,s∈Set.Icc 0 R →
        Real.exp (-s)/2≤ P.survive (extendMap K) e (degreeGateTime h s) ∧
          P.survive (extendMap K) e (degreeGateTime h s)≤2*Real.exp (-s) := by
    subst Q
    intro P K hK e
    obtain ⟨L,hL,hLogs⟩ := hWin r i g hg
    have heq : L=K := tendsto_nhds_unique hL hK
    subst L
    exact effective_core_marginal_band_closed P K e hR
      (fun s hs=>(hLogs s hs e).1.trans hHalf)
      (fun s hs q hq=>(le_abs_self _).trans_lt (((hLogs s hs e).2 q hq).2.trans_lt
        (hCap.trans_lt (by norm_num))))
  exact H os.toFinset (by simp [os,T,suffixCatalog]) hw

#print axioms effective_core_actual_common_band
end
end JSP960.TrueFourCycle
