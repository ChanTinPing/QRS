module

public import TrueFourCycleIndependentOffShortRelaxedRawCardCompatibility
public import TrueFourCycleIndependentOffShortInjectiveTailFromWidth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalInvariants
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- The three already-priced contributions are combined at a single
accepted index; all stopped averages are over precisely the same law.
The local width for completed signed trunks and the two positive
debts are neither independent nor conditioned on different hosts. -/
theorem off_short_actual_prefix_width_budget
    (N i d : ℕ) (good : ℕ→Graph→Prop) (b : ℝ)
    (A : Graph→Finset DegreeGateHostMarkedObject)
    (root transported error : Graph→ℝ) (q r l B : ℝ)
    (hq : 0≤q)
    (hField : ∀ G,good i G → offNativeAbsoluteSignedRows N d G (A G) b ≤
      q*(root G+transported G)+error G)
    (hR : guardedHostMean (physicalCompleteOffers N) good root i 0
      (physicalCompleteGraph N)≤r)
    (hL : guardedHostMean (physicalCompleteOffers N) good transported i 0
      (physicalCompleteGraph N)≤l)
    (hB : guardedHostMean (physicalCompleteOffers N) good error i 0
      (physicalCompleteGraph N)≤B) :
    guardedHostMean (physicalCompleteOffers N) good
      (fun G=>offNativeAbsoluteSignedRows N d G (A G) b) i 0
      (physicalCompleteGraph N)≤q*(r+l)+B := by
  simpa only [one_mul] using off_short_original_guarded_field_payment
    N i good (fun G=>offNativeAbsoluteSignedRows N d G (A G) b)
    root transported error q 1 1 r l B hq (by norm_num)
    (fun G hg=>by simpa only [one_mul] using hField G hg) hR hL hB

/-- Original accepted-prefix one-sided endpoint from the finite
signed field and the separately priced stopped costs. In particular
no separate full-prefix trace estimate, nor an independently supplied
gradient-paired probability budget, is used. -/
theorem off_short_injective_actual_from_port_costs
    (good : ℕ→ℕ→Graph→Prop) (depth : ℕ→ℕ→ℕ)
    (A : ℕ→ℕ→Graph→Finset DegreeGateHostMarkedObject)
    (K : ℕ→ℕ→Graph→Edge→ℝ) (c m q r l B : ℕ→ℕ→ℝ)
    (R L E : ℕ→ℕ→ℝ→Graph→ℝ)
    (hLocal : ∀ᶠ N : ℕ in atTop, ∀ i<lowerCommonSteps N,
      0≤c N i ∧ 0 < m N i ∧ 0≤q N i ∧
      (∀ G,good N i G→∀ z∈A N i G,z.1∈G.toFinset) ∧
      (∀ G,good N i G→∀ e∈G.toFinset,|K N i G e|≤c N i) ∧
      (∀ G,good N i G → m N i≤((liveProposals (physicalCompleteOffers N) G).card:ℝ)) ∧
      ∀ b∈Set.Icc (0:ℝ) 1,
        (∀ G,good N i G → offNativeAbsoluteSignedRows N (depth N i) G (A N i G) b ≤
          q N i*(R N i b G+L N i b G)+E N i b G) ∧
        guardedHostMean (physicalCompleteOffers N) (good N) (R N i b) i 0
          (physicalCompleteGraph N)≤r N i ∧
        guardedHostMean (physicalCompleteOffers N) (good N) (L N i b) i 0
          (physicalCompleteGraph N)≤l N i ∧
        guardedHostMean (physicalCompleteOffers N) (good N) (E N i b) i 0
          (physicalCompleteGraph N)≤B N i)
    (hSum : Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),
      (2*c N i/m N i)*(q N i*(r N i+l N i)+B N i))/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0))
    (hGuard : Tendsto (fun N=>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood (good N) 0 (physicalCompleteGraph N) w))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      ((∑ i∈range (lowerCommonSteps N),∫ b in (0:ℝ)..1,
        let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z
        (1-b)*offNativeRetainedDialScore N (depth N i) G (A N i G) (K N i G) b)
        < -(ε*(N:ℝ)^(3/2:ℝ))))) atTop (𝓝 0) := by
  refine off_short_injective_native_tail_from_stopped_width good depth A K c m
    (fun N i=>q N i*(r N i+l N i)+B N i) ?_ hSum hGuard ε hε
  filter_upwards [hLocal] with N hN
  intro i hi
  obtain ⟨hc,hm,hq,hA,hK,hC,hB⟩ := hN i hi
  refine ⟨hc,hm,hA,hK,hC,?_⟩
  intro b hb
  obtain ⟨hField,hR,hL,hE⟩ := hB b hb
  exact off_short_actual_prefix_width_budget N i (depth N i) (good N) b (A N i)
    (R N i b) (L N i b) (E N i b) (q N i) (r N i) (l N i) (B N i)
    hq hField hR hL hE

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
