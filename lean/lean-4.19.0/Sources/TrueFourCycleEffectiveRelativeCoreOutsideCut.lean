module

public import TrueFourCycleEffectiveRelativeCoreNativeOutside
public import TrueFourCycleEffectiveRelativeCoreHalfDepth
public import TrueFourCycleEffectiveRelativeCoreGapPower
public import TrueFourCycleEffectiveRelativeCoreBanGrowth
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set MeasureTheory JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.FirstMoment JSP960.BookSingleSurvival.IntegerCut
open scoped Classical Topology BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 2500000 in
theorem effective_core_native_outside_cut {a v c : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) (hc : 0≤c) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, ∀ g, degreeGateStrongPrefix N r a (lowerCommonSteps N) g →
      let h := lowerCommonD N
      let R := degreeGateNormHorizon h
      let all := physicalCompleteOffers N
      let os := suffixCatalog all g
      let hw : ∀ q∈os.toFinset,Eligible g q := fun q hq=>suffixCatalog_eligible all g q hq
      let C := physicalCatalog g os.toFinset hw
      ∀ B : Finset Offer, (B.card:ℝ)≤c*(1+Real.log (N:ℝ))^2 →
      ∃ K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ),
        Tendsto C.depthMap atTop (𝓝 K) ∧
        ∀ (L d : ℕ), (d=0 ∨ d-1≤L) → nativeTerminalDepth N/2≤d →
        ∀ (e : HostEdge g) (s : ℝ), s∈Set.Icc 0 R →
          let t := degreeGateTime h s
          let m := C.survive (extendMap K) e t
          let c := outsideSingleCall (os:=os) B L e
          |((Measure.pi (fun _ : Address Unit g (trimOffers os B) L=>clockMeasure))
            {ω | ((callScan c d t).run ω).2=true}).toReal-m|≤
            (61480*((N:ℝ)^(-sharedCutEta/2)/Real.sqrt h))*|m|+(N:ℝ)^(-A) := by
  filter_upwards [effective_core_native_outside_relative ha haε hv hvε,
    effective_core_halfdepth_native_factorial A,effective_core_polylog_ban_admitted hv hc,
    eventually_ge_atTop (12:ℕ)] with N hV hF hP hN
  intro r g hg h R all os hw C B hB
  have hD : h=sharedBFLD N (lowerCommonSteps N) := by
    unfold h
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  obtain ⟨K,hK,hOutside⟩ := hV r (lowerCommonSteps N) g hg B (hB.trans hP)
  have hRel := effective_core_gap_power N (lowerCommonSteps N) hN le_rfl hvε
  rw [←hD] at hOutside hRel
  refine ⟨K,hK,?_⟩
  intro L d hd hdep e s hs t m c
  obtain ⟨h8,hTail⟩ := hF d hdep
  have H := hOutside L d hd h8 e s hs
  refine H.trans (add_le_add ?_ hTail)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg m)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hRel (by norm_num)

#print axioms effective_core_native_outside_cut
end
end JSP960.TrueFourCycle
