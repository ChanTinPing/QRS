module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostLimitBound
public import BookPrivateCavitySameMStaticTrueDegreeGateHostCalPrefix
public import BookPrivateCavitySameMStaticTrueDegreeGateHostTemporalNumbers
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set NormedSpace JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def degreeGateAbsoluteWindowLength (N : ℕ) : ℕ := ⌈(Real.log (N:ℝ))^2⌉₊

def degreeGateAbsolutePhysicalCap (N i : ℕ) (a c : ℝ) : ℝ :=
  let D := wheelCutDensity N (lowerCommonM₀ N) i
  let p := degreeAuxMass N i/degreeAuxMass N 0
  let J := degreeGateAbsoluteWindowLength N
  let L := degreeGateRowRounded (N:ℝ) a D
  let H := 1+20*(N:ℝ)^(-a/4)
  degreeGatePrefixMainCurvCap N J c p D H + degreeGatePrefixTailCurvCap N J L D H

theorem degree_gate_density_physical_prefix (N i : ℕ) :
    wheelCutDensity N (lowerCommonM₀ N) i =
      (N:ℝ)*(degreeAuxMass N i/degreeAuxMass N 0)^2 := by
  simp [wheelCutDensity,degreeAuxMass,lowerCommonM₀,wheelCutMass]

theorem degree_gate_actual_prefix_curvature_abs {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (haε : a≤2*sharedCutEta) (hcm : 6*c≤1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ i≤lowerCommonSteps N,∀ base : Offer,∀ b∈Set.Icc (0:ℝ) 1,
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => degreeGatePhysicalCurvLimitAbs N G base b)
        i 0 (physicalCompleteGraph N) ≤ degreeGateAbsolutePhysicalCap N i a c := by
  have ha : 0<a := by linarith
  have hReal : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog : ∀ᶠ n : ℕ in atTop, 1≤Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp hReal).eventually_ge_atTop 1
  filter_upwards [degree_gate_prefix_limiting_absolute hc hca (hca.trans haε) hcm 6,
    degree_gate_physical_cal_from_good ha haε, hReal.eventually (degree_gate_actual_temporal_numbers ha),
    hLog,eventually_ge_atTop (12:ℕ)] with N hLim hCal hNum hLog hN
  intro i hi base b hb
  let D := wheelCutDensity N (lowerCommonM₀ N) i
  let p := degreeAuxMass N i/degreeAuxMass N 0
  let J := degreeGateAbsoluteWindowLength N
  let L := degreeGateRowRounded (N:ℝ) a D
  let H := 1+20*(N:ℝ)^(-a/4)
  let ζ := H^2-1
  let η := (L:ℝ)/D-1
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hD := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
  have hDL : (N:ℝ)^a≤D := (Real.rpow_le_rpow_of_exponent_le hN1 haε).trans hD.2.2.1
  have hh : 0<D := (Real.rpow_pos_of_pos (by linarith) _).trans_le hDL
  obtain ⟨hL,hLH,_,hH,_,hζ,hη,hHZ,hLη,hSmall⟩ := hNum D hDL hD.2.2.2
  have hJ : 2+2*(J:ℝ)≤6*(Real.log (N:ℝ))^2 := by
    have hCeil : (J:ℝ)<(Real.log (N:ℝ))^2+1 := Nat.ceil_lt_add_one (sq_nonneg _)
    nlinarith only [hCeil,hLog,sq_nonneg (Real.log (N:ℝ)-1)]
  have hp : (N:ℝ)*p^2 ≤ L := (degree_gate_density_physical_prefix N i).symm ▸ hLH
  let w := ENNReal.ofReal b
  letI : Fact (w≤1) := ⟨by unfold w; simpa using ENNReal.ofReal_le_ofReal hb.2⟩
  have hw : w.toReal=b := ENNReal.toReal_ofReal hb.1
  have hRow (G : Graph) (hg : t4ActualGood N a i G) : ∃ q,DegreeGatePhysicalRowCal N q G w D H :=
    hCal i hi G hg w
  have hBound := hLim i hi J hJ L hL hp D H ζ η hh hH hζ hη hHZ hLη hSmall w hRow base
  rwa [hw] at hBound

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
