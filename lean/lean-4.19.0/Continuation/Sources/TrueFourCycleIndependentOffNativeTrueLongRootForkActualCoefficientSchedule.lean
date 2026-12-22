module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkClockNumbers
public import TrueFourCycleIndependentOffNativeTrueLongRootForkJointAcceptedGuard
public import TrueFourCycleLongInjectiveActualClockNumbers
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory NormedSpace JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def offLongRootCoeffReady (N i L : ℕ) (G : Graph) (d : ℕ) : Prop :=
  let J := longInjectiveMiddleLogCut N 10
  let h := sharedBFLD N i
  let η := 20000*((J+1:ℕ):ℝ)*((N:ℝ)^offLongRootV)^3*longInjectiveDelta N i
  ∀ base dial,dial∈Icc (0:ℝ) 1→∀ p∈offNativeRootForkLongLengths J L,
    ∀ z∈offNativeTrueLongRootForkRoster N d L p.1 p.2 G base,
      |degreeGateNativeMarkedCoefficient N d G 1 dial z-
        (-1:ℝ)^(p.1+p.2)*(degreeGateModelQ h 1*degreeGateForkMass h p.1 p.2 0 1)|≤
        η*(degreeGateModelQ h 1*degreeGateForkMass h p.1 p.2 0 1)

theorem off_long_root_actual_coefficient_schedule (r L : ℕ) :
    ∃ D : ℕ→ℕ→ℕ,∀ᶠ N : ℕ in atTop,∀ i G,
      offLongRootJointGuard r N i G → ∀ d≥D N i,offLongRootCoeffReady N i L G d := by
  let a := offShortReleaseCutA
  let v := offLongRootV
  have ha : 0<a := by norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have hv : 0<v := by norm_num [v,offLongRootV,longInjectiveGradGain,
    terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have haε : a/4≤2*sharedCutEta := by norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hReady : ∀ᶠ N : ℕ in atTop,∀ i G,
      offLongRootJointGuard r N i G→∃ D,∀ d≥D,offLongRootCoeffReady N i L G d := by
    filter_upwards [off_long_root_actual_clock_numbers,longInjective_actual_finite_all_dials ha hv haε,
      eventually_ge_atTop (12:ℕ)] with N hNum hWin hN
    intro i G hg
    have hOld : t4ActualGood N a i G := hg.1.2.1
    have hG : G.Sublist (physicalCompleteGraph N) := hg.1.2.2
    have hSharp : sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G := hg.2.1.1
    let h := sharedBFLD N i
    let S := degreeGateNormHorizon h
    let X := (N:ℝ)^v
    let J := longInjectiveMiddleLogCut N 10
    let δ := longInjectiveDelta N i
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ t∈T,Eligible G t := fun _ ht=>(mem_filter.mp ht).2
    let C := physicalCatalog G T hw
    let K := degreeGateEdgeCatalog T
    obtain ⟨h1,hδ,hδ1,hX,hS,_,hSX,hInv,hSmall,hCal⟩ := hNum i hSharp.1
    have hh : 0<h := zero_lt_one.trans_le h1
    have hδ' : 0<δ := (one_div_pos.mpr hh).trans_le hInv
    obtain ⟨q,hq⟩ := hWin i G hOld hSharp X δ δ hX hSX le_rfl hδ1 le_rfl hInv hδ' hSmall
    obtain ⟨hReg,hHit⟩ := longInjective_actual_clock_band_price h S δ X hh hS hδ hX hSX hInv hSmall
    refine ⟨q+J+1,?_⟩
    intro d hd
    unfold offLongRootCoeffReady
    dsimp only
    intro base dial hdial p hp z hz
    apply off_long_root_actual_coefficient_at_common_depth N i d q L J G base hG h X δ hh hX hδ hd hCal
      _ dial hdial p hp z hz
    intro τ j hj a hFa
    let : Fact (a≤1) := hFa
    obtain ⟨hr,hc⟩ := hq j hj τ a
    exact ⟨fun e Z hZ s hs=>(hr e Z hZ s hs).trans
      (mul_le_mul_of_nonneg_right hReg (by unfold degreeGateModelQ; positivity)),
      fun e b hb s hs=>(hc e b hb s hs).trans hHit⟩
  have hGlobal : ∀ᶠ N : ℕ in atTop,∃ D : ℕ→ℕ,∀ i G,
      offLongRootJointGuard r N i G → ∀ d≥D i,offLongRootCoeffReady N i L G d := by
    filter_upwards [hReady] with N hN
    exact off_long_root_common_actual_depth N (offLongRootJointGuard r N)
      (fun i G d=>offLongRootCoeffReady N i L G d) (fun i G hg=>hg.1.2.2) hN
  let D (N : ℕ) := if h : ∃ D : ℕ→ℕ,∀ i G,offLongRootJointGuard r N i G →
      ∀ d≥D i,offLongRootCoeffReady N i L G d then Classical.choose h else fun _=>0
  refine ⟨D,?_⟩
  filter_upwards [hGlobal] with N h
  simpa only [D,dite_eq_left h] using Classical.choose_spec h

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
