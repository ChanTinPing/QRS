module

public import TrueFourCycleIndependentOffShortNativeRowClockFilter
public import TrueFourCycleIndependentOffShortGuardedFieldPayment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalInvariants
open scoped Classical BigOperators Topology Interval
noncomputable section

def offNativeAbsoluteSignedRows (N d : ℕ) (G : Graph)
    (A : Finset DegreeGateHostMarkedObject) (b : ℝ) : ℝ :=
  ∑ e∈G.toFinset,|∑ z∈A.filter (fun z=>z.1=e),
    degreeGateNativeMarkedCoefficient N d G 1 b z|

/-- The interface with actual signed transport is the row-width on the
same stopped prefix, not a second bound on the gradient-weighted score. -/
theorem off_short_native_stopped_price_from_signed_width
    (N i d : ℕ) (good : ℕ→Graph→Prop)
    (A : Graph→Finset DegreeGateHostMarkedObject) (K : Graph→Edge→ℝ)
    (b c m width : ℝ) (hc : 0≤c) (hm : 0 < m)
    (hRoster : ∀ G,good i G→∀ z∈A G,z.1∈G.toFinset)
    (hGrad : ∀ G,good i G→∀ e∈G.toFinset,|K G e|≤c)
    (hCard : ∀ G,good i G→m≤((liveProposals (physicalCompleteOffers N) G).card:ℝ))
    (hWidth : guardedHostMean (physicalCompleteOffers N) good
      (fun G=>offNativeAbsoluteSignedRows N d G (A G) b)
      i 0 (physicalCompleteGraph N)≤width) :
    guardedHostMean (physicalCompleteOffers N) good
      (fun G=>|offNativeRetainedDialScore N d G (A G) (K G) b|)
      i 0 (physicalCompleteGraph N)≤(2*c/m)*width := by
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N) good
    _ (fun G=>(2*c/m)*offNativeAbsoluteSignedRows N d G (A G) b)
    0 i (physicalCompleteGraph N) (fun G hg=>?_)).trans ?_
  · have hg' : good i G := by simpa using hg
    exact off_short_native_signed_row_gradient N d G (A G) G.toFinset
      (K G) b c m hc hm (hCard G hg') (hRoster G hg') (hGrad G hg')
  · rw [guardedHostMean_mul]
    exact mul_le_mul_of_nonneg_left hWidth (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy