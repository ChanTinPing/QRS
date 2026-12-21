module

public import TrueFourCycleOriginalFilteredMarginal
public import TrueFourCycleDirectForecastDebt
@[expose] public section

/-! Draft exact mask-debt identification at the original accepted
cut. The unmasked matrix is the genuine conditional M field, not a
sampling or private proxy. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity
open Filter Finset JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.RankPermutation
open scoped BigOperators Topology Classical
noncomputable section

theorem direct_forecast_rim_edges {n : ℕ} (v : DirectFourLabels n) (j : Fin 4) :
    labelledOrdinaryRimEdge v.val j =
      nativeRimEdges (v.val 0) (v.val 1) (v.val 2) (v.val 3) j := by
  fin_cases j <;> simp [labelledOrdinaryRimEdge,nativeRimEdges]

theorem direct_forecast_rim_rank_marginals
    (n : ℕ) (v : DirectFourLabels n) (h : PrefixTrace (lowerCommonSteps n)) (j : Fin 4) :
    let T := physicalCompleteOffers n
    let g := host (physicalCompleteGraph n) h
    let rim := nativeRimEdges (v.val 0) (v.val 1) (v.val 2) (v.val 3)
    nativeDirectLiteralRimOn n v j h =
        suffixMarginal (suffixLaw T g) (terminalRimReadout T g rim) j ∧
      nativeDirectLiteralRimOff n v j h =
        suffixMarginal (suffixLaw T g) (nativeRimOffReadout T g
          (v.val 0) (v.val 1) (v.val 2) (v.val 3)) j := by
  classical
  intro T g rim
  let os := suffixCatalog T g
  have hE := direct_forecast_rim_edges v j
  constructor
  · change rawResourceMarginal os.toFinset g (labelledOrdinaryRimEdge v.val j) 1=_
    rw [raw_resource_marginal_original_full_rank T g,hE]
    rfl
  · have hV : directNamedRoots v=
      ({(v.val 0).val,(v.val 1).val,(v.val 2).val,(v.val 3).val}:Finset ℕ) := by
      simpa [rotatedRoot] using direct_rotated_roots v 0
    let p := fun U=> !nativeRimInternal (v.val 0) (v.val 1) (v.val 2) (v.val 3) U
    have hOs : nativeDirectOffRoster n (directNamedRoots v) h=os.filter p := by
      unfold nativeDirectOffRoster nativeAllInternalOff
      change os.filter (fun U=>decide (¬faceVerts U⊆directNamedRoots v))=os.filter p
      congr 1
      funext U
      by_cases hIn : faceVerts U⊆directNamedRoots v <;>
        simp [p,nativeRimInternal,←hV,hIn]
    change rawResourceMarginal (nativeDirectOffRoster n (directNamedRoots v) h).toFinset g
      (labelledOrdinaryRimEdge v.val j) 1=_
    rw [hOs,raw_resource_marginal_original_filtered_rank T g p,hE]
    rfl

theorem direct_forecast_mask_error_le_debt
    (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) :
    let g := host (physicalCompleteGraph n) h
    let q := nativePrefixMeanDensity n g
    |cycleFold (cycleWeight (fun u v=>nativePrefixTrueMarginal n g u v-q))-
      prefixIndependentOffRaw n g| ≤ nativeDirectLiteralProductDebt n q h := by
  classical
  intro g q
  rw [←native_unmasked_rim_marginal_fold n g q]
  unfold prefixIndependentOffRaw
  rw [←direct_label_sum_eq_cycleFold,←direct_label_sum_eq_cycleFold,←sum_sub_distrib]
  unfold nativeDirectLiteralProductDebt
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro v _
  unfold nativeRimIndependentOff
  have hOn (j : Fin 4) := (direct_forecast_rim_rank_marginals n v h j).1
  have hOff (j : Fin 4) := (direct_forecast_rim_rank_marginals n v h j).2
  simp only [hOn,hOff]
  exact le_rfl

theorem direct_forecast_mask_lower_for_off_join (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) :
    let g := host (physicalCompleteGraph n) h
    let q := nativePrefixMeanDensity n g
    cycleFold (cycleWeight (fun u v=>nativePrefixTrueMarginal n g u v-q))-
      nativeDirectLiteralProductDebt n q h ≤ prefixIndependentOffRaw n g := by
  intro g q
  have hh := (abs_le.mp (direct_forecast_mask_error_le_debt n h)).2
  linarith only [hh]

#print axioms direct_forecast_rim_rank_marginals
#print axioms direct_forecast_mask_lower_for_off_join
end
end JSP960.TrueFourCycle
