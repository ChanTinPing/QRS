module

public import TrueFourCycleIndependentOffShortNativeStoppedWidth
public import TrueFourCycleIndependentOffShortRerootLiteralExposures
public import TrueFourCycleIndependentOffShortFinitePortNegativeKernel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalInvariants
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- One-sided tail for a retained signed sector from its stopped
row-width ledger. This interface can be applied to the injective
sector alone, without any premise about the sole-alias sector. -/
theorem off_short_injective_native_tail_from_stopped_width
    (good : ℕ→ℕ→Graph→Prop) (depth : ℕ→ℕ→ℕ)
    (A : ℕ→ℕ→Graph→Finset DegreeGateHostMarkedObject)
    (grad : ℕ→ℕ→Graph→Edge→ℝ) (c m width : ℕ→ℕ→ℝ)
    (hLocal : ∀ᶠ N : ℕ in atTop, ∀ i<lowerCommonSteps N,
      0≤c N i ∧ 0 < m N i ∧
      (∀ G,good N i G→∀ z∈A N i G,z.1∈G.toFinset) ∧
      (∀ G,good N i G→∀ e∈G.toFinset,|grad N i G e|≤c N i) ∧
      (∀ G,good N i G→m N i≤((liveProposals (physicalCompleteOffers N) G).card:ℝ)) ∧
      ∀ b∈Set.Icc (0:ℝ) 1,
        guardedHostMean (physicalCompleteOffers N) (good N)
          (fun G=>offNativeAbsoluteSignedRows N (depth N i) G (A N i G) b)
          i 0 (physicalCompleteGraph N)≤width N i)
    (hSum : Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),
      (2*c N i/m N i)*width N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0))
    (hGuard : Tendsto (fun N=>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood (good N) 0 (physicalCompleteGraph N) w))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      ((∑ i∈range (lowerCommonSteps N),∫ b in (0:ℝ)..1,
        let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z
        (1-b)*offNativeRetainedDialScore N (depth N i) G (A N i G) (grad N i G) b)
        < -(ε*(N:ℝ)^(3/2:ℝ))))) atTop (𝓝 0) := by
  refine off_short_native_retained_lower_tail good depth A grad
    (fun N i=>(2*c N i/m N i)*width N i) ?_ hSum hGuard ε hε
  filter_upwards [hLocal] with N hN
  intro i hi b hb
  obtain ⟨hc,hm,hR,hK,hC,hW⟩ := hN i hi
  exact off_short_native_stopped_price_from_signed_width N i (depth N i) (good N)
    (A N i) (grad N i) b (c N i) (m N i) (width N i)
    hc hm hR hK hC (hW b hb)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
