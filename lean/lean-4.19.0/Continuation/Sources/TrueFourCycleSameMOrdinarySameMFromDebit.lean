module

public import TrueFourCycleSameMOrdinaryActualOff
public import TrueFourCycleSameMOrdinaryRawInterface
public import TrueFourCycleSameMCommonCutOrdinaryOnly
@[expose] public section

/-! Source-only final one-sided same-M consumer. The conditional signed
post-quarter debit is the only explicit probability hypothesis. -/
namespace JSP960.TrueFourCycle
open Finset Set Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

theorem ordinary_actual_independent_off_ordered_prefix_tail (base : Offer)
    (hDebit : ∀ r : ℕ, ordinaryPostQuarterDebitSmall r nativeC4CutA base) :
    Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixIndependentOffOrdered n (host (physicalCompleteGraph n) w) <
        -((n:ℝ)^(3/2:ℝ)/512)))) atTop (𝓝 0) := by
  have H := ordinary_actual_independent_off_forecast_rank_tail base hDebit (1/512) (by norm_num)
  apply H.congr
  intro n
  have hScale : (1/512:ℝ)*(n:ℝ)^(3/2:ℝ)=(n:ℝ)^(3/2:ℝ)/512 := by ring
  change prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>decide
    (cycleFold (nativeRimIndependentOff (n:=n) (physicalCompleteOffers n)
      (t4ActualPrefixHost n r) (nativeC4PrefixPredictedDensity n r)) <
        -((1/512:ℝ)*(n:ℝ)^(3/2:ℝ)))) = _
  rw [hScale]
  exact sameM_native_independent_off_raw_rank_law n

theorem actual_static_sameM_TV_one_of_post_quarter_signed_debit
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (base : Offer)
    (hDebit : ∀ r : ℕ, ordinaryPostQuarterDebitSmall r nativeC4CutA base) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) :=
  actual_static_sameM_TV_one_of_common_cut_ordinary_off hInf
    (sameM_native_independent_off_lower_of_ordered_raw
      (ordinary_actual_independent_off_ordered_prefix_tail base hDebit))

#print axioms ordinary_actual_independent_off_ordered_prefix_tail
#print axioms actual_static_sameM_TV_one_of_post_quarter_signed_debit
end
end JSP960.TrueFourCycle
