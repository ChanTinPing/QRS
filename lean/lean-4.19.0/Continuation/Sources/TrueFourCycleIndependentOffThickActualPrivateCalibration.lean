module

public import TrueFourCycleIndependentOffThickRestrictedGradientSum
public import TrueFourCycleIndependentOffNativeTrueLongRootForkClockNumbers
public import TrueFourCycleLongInjectiveSingleFace
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology
noncomputable section

/-- The actual full-private weight at dial zero from the sharper
moving live stripe, with the same physical predictor as the generator. -/
theorem off_thick_actual_private_sharp_calibration {a : ℝ} (ha : 0<a) (haη : a/4≤2*sharedCutEta) :
    ∀ᶠ N : ℕ in atTop,∀ i G,t4ActualGood N a i G →
      sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G →
      let h := sharedBFLD N i
      let δ := longInjectiveDelta N i
      let X := (N:ℝ)^offLongRootV
      ∀ base e,e∈G.toFinset →
        |degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) G -
          degreeGateModelQ h 1| ≤ degreeGateModelQ h 1*(1000*X^3*δ) := by
  let v := offLongRootV
  have hv : 0<v := by norm_num [v,offLongRootV,longInjectiveGradGain,
    terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  filter_upwards [degree_gate_longInjective_moving_actual_baseline ha hv haη,
    off_long_root_actual_clock_numbers,eventually_ge_atTop (12:ℕ)] with N hBase hNum hN
  intro i G hg hSharp h δ X base e he
  let A := physicalCompleteOffers N
  let T := liveProposals A G
  have hOld : t4ActualGood N a i G := hg
  have hi : i≤lowerCommonSteps N := hSharp.1
  obtain ⟨h1,hδ,hδ1,hX,_,_,hXS,hInv,hSmall,_⟩ := hNum i hi
  have hh : 0<h := zero_lt_one.trans_le h1
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    unfold h
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hXB : 500*X^3*δ≤1 := by
    have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hX (n:=2))
      (show 0≤1000*X^3*δ by positivity)
    nlinarith only [hSmall,h]
  have hLive : T.Nonempty := degree_gate_t4_good_nonempty N hN a ha i G hOld
  obtain ⟨t,ht⟩ := hLive
  let τ : CutFace T := ⟨t,ht⟩
  obtain ⟨M,hM,hWin⟩ := hBase i G hOld hSharp X δ hX (by simpa only [←hEq] using hXS)
    le_rfl hδ1 le_rfl (by simpa only [←hEq] using hInv) hSmall τ
  obtain ⟨hND,_,hGeo⟩ := complete_accepted_geometry hOld.1.1.2.1
  have hc (f : Edge) (hf : f∈G) : canonicalEdge f.1 f.2=f :=
    Prod.ext (min_eq_left (hGeo f hf).1.le) (max_eq_right (hGeo f hf).1.le)
  have hRoot := degree_gate_physical_root_pay_close_of_log A G base hND hc h (500*X^3*δ)
    hh hXB τ M hM (fun s hs e=>(hWin s hs.1.le
      (by simpa only [←hEq] using hs.2) 0 (by norm_num)).1 s ⟨hs.1.le,le_rfl⟩ e) e he
  exact hRoot.trans_eq (by simp only [degreeGateModelQ,mul_one,degreeGateNormHorizon]; ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
