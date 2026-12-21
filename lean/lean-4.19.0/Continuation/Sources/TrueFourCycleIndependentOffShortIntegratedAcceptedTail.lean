module

public import TrueFourCycleIndependentOffShortGuardedDialFubini
public import TrueFourCycleIndependentOffShortAcceptedOneSided
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter Set MeasureTheory
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- Exact original accepted-prefix lower tail from a per-state dial
price. No additional trace-average premise remains. The field F
includes the signed gradient and actual live denominator, before
multiplication by the Taylor dial weight 1−b. -/
theorem off_short_accepted_integrated_phase_tail
    (good : ℕ→ℕ→Graph→Prop) (F : ℕ→ℕ→Graph→ℝ→ℝ)
    (price : ℕ→ℕ→ℝ)
    (hC : ∀ N i G,Continuous (F N i G))
    (hPay : ∀ᶠ N : ℕ in atTop,∀ i < lowerCommonSteps N,∀ b∈Set.Icc (0:ℝ) 1,
      guardedHostMean (physicalCompleteOffers N) (good N)
        (fun G=>|F N i G b|) i 0 (physicalCompleteGraph N)≤price N i)
    (hSum : Tendsto (fun n => (∑ i∈Finset.range (lowerCommonSteps n),price n i) /
      (n:ℝ)^(3/2:ℝ)) atTop (𝓝 0))
    (hGuard : Tendsto (fun N =>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood (good N) 0 (physicalCompleteGraph N) w))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      ((∑ i∈Finset.range (lowerCommonSteps N), ∫ b in (0:ℝ)..1,
          (1-b)*F N i (offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z) b)
        < -(ε*(N:ℝ)^(3/2:ℝ))))) atTop (𝓝 0) := by
  let keep (N : ℕ) (w : PrefixTrace (lowerCommonSteps N)) :=
    decide (traceGood (good N) 0 (physicalCompleteGraph N) w)
  let score (N i : ℕ) (G : Graph) := ∫ b in (0:ℝ)..1,(1-b)*F N i G b
  let cost (N i : ℕ) (w : PrefixTrace (lowerCommonSteps N)) :=
    score N i (offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w)
  have hBad : Tendsto (fun n=>prob (independentOffPrefixLaw n) (fun w=> !(keep n w))) atTop (𝓝 0) := by
    simpa only [keep,decide_not] using hGuard
  have hEach : ∀ᶠ n : ℕ in atTop,∀ i < lowerCommonSteps n,
      mean (independentOffPrefixLaw n) (fun w=>if keep n w then |cost n i w| else 0)≤price n i := by
    filter_upwards [hPay] with n hp
    intro i hi
    have hProj := off_native_full_prefix_to_stopped_host (physicalCompleteOffers n) (good n)
      (fun G=>|score n i G|) (fun G=>abs_nonneg _) i
      (lowerCommonSteps n) 0 (physicalCompleteGraph n) hi.le
    have hInt := off_native_guarded_integrated_cost_bound (physicalCompleteOffers n)
      (good n) (F n i) (hC n i) i 0 (physicalCompleteGraph n) (price n i) (hp i hi)
    simpa only [independentOffPrefixLaw,cost,keep,decide_eq_true_eq] using hProj.trans hInt
  exact off_short_original_accepted_one_sided keep cost price hEach hSum hBad ε hε

end
end JSP960.TrueFourCycle
