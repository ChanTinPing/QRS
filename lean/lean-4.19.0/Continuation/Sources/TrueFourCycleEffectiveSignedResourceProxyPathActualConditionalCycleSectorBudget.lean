module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualConditionalCycleSectorSplit
public import TrueFourCyclePrefixSourceSectorBridge
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Matrix
noncomputable section

/-- Quantitative splice into the four original sectors at one center.
Direct debt is part of the independent-OFF sector, not a fifth
correlated term; epsilon pays only the unbanned marginal comparison. -/
theorem effective_proxy_actual_natural_mean_lower
    (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) (base : Offer) (q : ℝ)
    (hg : Canonical (rawProxyHost n h)) (a b c d e ε : ℝ)
    (hcap : 0 < nativeC4DensityCapacity n q)
    (hRestore :
      (8 * nativeC4DensityCapacity n q)*a ≤ cycleFold
        (nativeRimRestoreTerm (n:=n) (physicalCompleteOffers n) (rawProxyHost n h) q))
    (hDirect :
      -(8 * nativeC4DensityCapacity n q)*b ≤
        nativeC4DirectIndependentDebt n (physicalCompleteOffers n) (rawProxyHost n h) q)
    (hAdjacent :
      -(8 * nativeC4DensityCapacity n q)*c ≤ cycleFold
        (nativeRimAdjacentOff (n:=n) (physicalCompleteOffers n) (rawProxyHost n h) q))
    (hHigh :
      -(8 * nativeC4DensityCapacity n q)*d ≤ cycleFold
        (nativeRimHigherOff (n:=n) (physicalCompleteOffers n) (rawProxyHost n h) q))
    (hPrivate :
      -(nativeC4DensityCapacity n q)*e ≤
        signedC4 (signedCenter (nativePrefixGradientField n (rawProxyHost n h) base) q))
    (hSelf :
      signedC4 (signedCenter (nativePrefixGradientField n (rawProxyHost n h) base) q)
        - (nativeC4DensityCapacity n q)*ε ≤
      signedC4 (signedCenter (effectiveProxyActualConditionalMatrix n h) q)) :
    a-b-c-d-e-ε ≤
      nativeTerminalC4Mean n (physicalCompleteOffers n) (rawProxyHost n h) q /
        nativeC4DensityCapacity n q := by
  apply (le_div_iff₀ hcap).2
  have hEq := effective_proxy_actual_natural_mean_four_sector n h q hg
  dsimp only at hEq
  nlinarith only [hEq,hRestore,hDirect,hAdjacent,hHigh,hPrivate,hSelf]

end
end JSP960.TrueFourCycle
