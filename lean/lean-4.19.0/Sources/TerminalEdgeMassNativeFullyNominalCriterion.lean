module

public import TerminalEdgeMassNativeScaleTransfer
public import TerminalEdgeMassNativeSuffixSharp
public import TerminalDegreeNativePredictorInitialMassSharp
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CriticalQuery JSP960.CriticalQuery.FixedSample
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival PrefixMixture GlobalRankLaw IntegerCut JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

def nativeEdgeMassCentered (n : ℕ) (z : OriginalRank n) :=
  nativeActualTerminalEdges n z-(n:ℝ)*nativeDegreeScale n/2

def nativePrefixEdgeMassCentered (base : Offer) (n : ℕ) (z : OriginalRank n) :=
  degreeGateEdgeMassCentered n base (t4ActualPrefixHost n z) ()

theorem native_edge_mass_sharp_precision_iff_prefix (base : Offer) :
    EdgeMassScaledSmall nativeRankSampleLaw (fun n=>(n:ℝ)^(5/4:ℝ)) nativeEdgeMassCentered ↔
    EdgeMassScaledSmall nativeRankSampleLaw (fun n=>(n:ℝ)^(5/4:ℝ)) (nativePrefixEdgeMassCentered base) := by
  apply edge_mass_scaled_small_transfer
  intro ε hε
  let a := canonicalBFLGamma/2
  let v := canonicalBFLGamma/10000000
  have ha : 0<a := by norm_num [a,canonicalBFLGamma,canonicalBFLM]
  have haγ : a<canonicalBFLGamma := by norm_num [a,canonicalBFLGamma,canonicalBFLM]
  have hv : 0<v := by norm_num [v,canonicalBFLGamma,canonicalBFLM]
  have hvε : v≤canonicalBFLGamma/10000 := by norm_num [v,canonicalBFLGamma,canonicalBFLM]
  have hInit := native_degree_initial_mass_error_sharp ha haγ hv hvε
  have hSuffix := native_actual_edge_mass_suffix_predictor_small ha haγ base 1 (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSuffix (Eventually.of_forall ?_) ?_
  · intro n
    exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
      (by unfold bit; split <;> norm_num)
  have hGrow := eventual_const_rpow_absorption (c:=2/ε) (show (9/8:ℝ)<5/4 by norm_num)
  filter_upwards [hInit,hGrow] with n hInit hGrow
  let N := (n:ℝ)
  have hT : 2*N^(9/8:ℝ)≤ε*N^(5/4:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hGrow hε.le
    convert h using 1
    field_simp [hε.ne']; ring
  apply prob_mono_on
  intro z _ hz
  apply decide_eq_true
  have hZ := of_decide_eq_true hz
  dsimp only [nativeEdgeMassCentered,nativePrefixEdgeMassCentered,degreeGateEdgeMassCentered] at hZ
  have hEq : (nativeActualTerminalEdges n z-N*nativeDegreeScale n/2)-
      (degreeGateEdgeMassScore n base (t4ActualPrefixHost n z)-degreeGateEdgeMassScore n base (physicalCompleteGraph n)) =
      (nativeActualTerminalEdges n z-degreeGateEdgeMassScore n base (t4ActualPrefixHost n z))+
      (degreeGateEdgeMassScore n base (physicalCompleteGraph n)-N*nativeDegreeScale n/2) := by ring
  rw [hEq] at hZ
  have hi := hInit base
  have hS := abs_add_le (nativeActualTerminalEdges n z-degreeGateEdgeMassScore n base (t4ActualPrefixHost n z))
    (degreeGateEdgeMassScore n base (physicalCompleteGraph n)-N*nativeDegreeScale n/2)
  change (1:ℝ)*N^(9/8:ℝ)<
    |nativeActualTerminalEdges n z-degreeGateEdgeMassScore n base (t4ActualPrefixHost n z)|
  linarith only [hZ,hS,hi,hT]

#print axioms native_edge_mass_sharp_precision_iff_prefix

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
