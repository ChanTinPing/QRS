module

public import TrueFourCycleIndependentOffShortOriginalDialContinuous
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalInvariants
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

def offNativeRetainedDialScore (N d : ℕ) (G : Graph) (A : Finset DegreeGateHostMarkedObject)
    (grad : Edge→ℝ) (b : ℝ) : ℝ :=
  2*(∑ z∈A,grad z.1*degreeGateNativeMarkedCoefficient N d G 1 b z) /
      ((liveProposals (physicalCompleteOffers N) G).card:ℝ)

/-- Native retained one-sided endpoint. Select A from the original
one-orientation derivative roster, so its factor two is paid just
once. This consumes the per-dial stopped price directly. -/
theorem off_short_native_retained_lower_tail
    (good : ℕ→ℕ→Graph→Prop) (depth : ℕ→ℕ→ℕ)
    (A : ℕ→ℕ→Graph→Finset DegreeGateHostMarkedObject)
    (grad : ℕ→ℕ→Graph→Edge→ℝ) (price : ℕ→ℕ→ℝ)
    (hPay : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,∀ b∈Set.Icc (0:ℝ) 1,
      guardedHostMean (physicalCompleteOffers N) (good N)
        (fun G=>|offNativeRetainedDialScore N (depth N i) G (A N i G) (grad N i G) b|)
        i 0 (physicalCompleteGraph N)≤price N i)
    (hSum : Tendsto (fun n=>(∑ i∈Finset.range (lowerCommonSteps n),price n i)/
      (n:ℝ)^(3/2:ℝ)) atTop (𝓝 0))
    (hGuard : Tendsto (fun N=>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood (good N) 0 (physicalCompleteGraph N) w))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      ((∑ i∈Finset.range (lowerCommonSteps N), ∫ b in (0:ℝ)..1,
        let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z
        (1-b)*offNativeRetainedDialScore N (depth N i) G (A N i G) (grad N i G) b)
        < -(ε*(N:ℝ)^(3/2:ℝ))))) atTop (𝓝 0) := by
  let F (N i : ℕ) (G : Graph) := offNativeRetainedDialScore N (depth N i) G (A N i G) (grad N i G)
  have hC (N i : ℕ) (G : Graph) : Continuous (F N i G) := by
    unfold F offNativeRetainedDialScore
    simpa only [mul_div_assoc] using
      (continuous_const : Continuous (fun _ : ℝ => (2:ℝ))).mul
        (off_native_retained_signed_dial_continuous N (depth N i) G (A N i G) (grad N i G) 1)
  exact off_short_accepted_integrated_phase_tail good F price hC hPay hSum hGuard ε hε

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
