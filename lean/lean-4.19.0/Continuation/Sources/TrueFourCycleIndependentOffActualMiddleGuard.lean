module

public import TrueFourCycleIndependentOffActualMiddlePrice
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualLimitBound
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology
noncomputable section

/-- The existing original accepted-state gate supplies all row/dial
inputs of the middle price for the same physical density. The finite
calibration depth can depend on the dial; the price cannot. -/
theorem off_native_actual_middle_on_guard {a : ℝ}
    (ha : 0<a) (haε : a≤2*sharedCutEta) :
    ∀ᶠ N : ℕ in atTop, ∀ i≤lowerCommonSteps N, ∀ G,t4ActualGood N a i G →
      ∀ b∈Set.Icc (0:ℝ) 1, ∃ q,
        ∀ d J : ℕ, ∀ (K : Edge→ℝ) (D : ℝ), 0≤D →
        (∀ e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G), |K e|≤D) →
        let h := wheelCutDensity N (lowerCommonM₀ N) i
        let H := 1+20*(N:ℝ)^(-a/4)
        let L := degreeGateRowRounded (N:ℝ) a h
        |∑ e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G),
          ∑ t∈liveProposals (physicalCompleteOffers N) G,
          K e*degreeGateNativeCurvMiddle N d q J G e t 1 b| ≤
          D*degreeGatePrefixTailCurvCap N J L h H := by
  have hReal : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [degree_gate_physical_cal_from_good ha haε,
    hReal.eventually (degree_gate_actual_temporal_numbers ha),
    eventually_ge_atTop (12:ℕ)] with N hCal hNum hN
  intro i hi G hg b hb
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  let H := 1+20*(N:ℝ)^(-a/4)
  let L := degreeGateRowRounded (N:ℝ) a h
  let ζ := H^2-1
  let η := (L:ℝ)/h-1
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hD := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
  have hLo : (N:ℝ)^a≤h := (Real.rpow_le_rpow_of_exponent_le hN1 haε).trans hD.2.2.1
  have hh : 0<h := (Real.rpow_pos_of_pos (by linarith) _).trans_le hLo
  obtain ⟨hL,_,_,hH,_,hζ,hη,hHZ,hLη,hSmall⟩ := hNum h hLo hD.2.2.2
  let w := ENNReal.ofReal b
  letI : Fact (w≤1) := ⟨by unfold w; simpa using ENNReal.ofReal_le_ofReal hb.2⟩
  have hw : w.toReal=b := ENNReal.toReal_ofReal hb.1
  obtain ⟨q,hQ⟩ := hCal i hi G hg w
  refine ⟨q,?_⟩
  intro d J K D hD0 hGrad
  have hPay := off_native_actual_middle_cost N d q J L G 1 h H ζ η w
    (by norm_num) hh hH hζ hη hHZ hLη hSmall hQ
    (degree_gate_native_host_row_bound N a i L G hg hL) K D hD0 hGrad
  simpa only [hw,degreeGatePrefixTailCurvCap] using hPay

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
