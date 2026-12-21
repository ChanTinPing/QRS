module

public import TrueFourCycleIndependentOffShortOriginalRejectedAllRootsStopped
public import TrueFourCycleIndependentOffShortActualStoppedCalibratedPorts
public import TrueFourCycleIndependentOffShortSameClockFactorialDebt
public import TrueFourCycleIndependentOffShortActualRowsFromPortIdentity
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalInvariants
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- Exact accepted-process endpoint with the three debts in their
native clock units. R is the root polynomial width and L is the
transported negative-kernel width. The three signed differences
are kept separate and accumulate on the very same stopping event. -/
theorem off_short_injective_actual_tail_three_native_costs
    (good : ℕ→ℕ→Graph→Prop) (depth : ℕ→ℕ→ℕ)
    (A : ℕ→ℕ→Graph→Finset DegreeGateHostMarkedObject)
    (K : ℕ→ℕ→Graph→Edge→ℝ)
    (c m q h η M r l U : ℕ→ℕ→ℝ) (J₀ : ℕ→ℕ→ℕ)
    (R L : ℕ→ℕ→ℝ→Graph→ℝ)
    (real admitted relaxed infinite finite : ℕ→ℕ→ℝ→Graph→Edge→ℝ)
    (hLocal : ∀ᶠ N : ℕ in atTop, ∀ i<lowerCommonSteps N,
      0≤c N i ∧ 0< m N i ∧ 0≤q N i ∧
      (∀ G,good N i G→∀ z∈A N i G,z.1∈G.toFinset) ∧
      (∀ G,good N i G→∀ e∈G.toFinset,|K N i G e|≤c N i) ∧
      (∀ G,good N i G→m N i≤((liveProposals (physicalCompleteOffers N) G).card:ℝ)) ∧
      ∀ b∈Set.Icc (0:ℝ) 1,
        (∀ G,good N i G → offNativeAbsoluteSignedRows N (depth N i) G (A N i G) b ≤
          q N i*(R N i b G+L N i b G)+
          ∑ e∈G.toFinset, |(real N i b G e-admitted N i b G e)+
            (admitted N i b G e-relaxed N i b G e)+(infinite N i b G e-finite N i b G e)|) ∧
        guardedHostMean (physicalCompleteOffers N) (good N) (R N i b) i 0
          (physicalCompleteGraph N)≤r N i ∧
        guardedHostMean (physicalCompleteOffers N) (good N) (L N i b) i 0
          (physicalCompleteGraph N)≤l N i ∧
        guardedHostMean (physicalCompleteOffers N) (good N) (fun G=>
          ∑ e∈G.toFinset,|real N i b G e-admitted N i b G e|)
          i 0 (physicalCompleteGraph N)≤U N i*((3*Real.exp 2)*h N i*η N i) ∧
        guardedHostMean (physicalCompleteOffers N) (good N) (fun G=>
          ∑ e∈G.toFinset,|admitted N i b G e-relaxed N i b G e|)
          i 0 (physicalCompleteGraph N)≤U N i*((12*Real.exp 1)*M N i*degreeGateNormHorizon (h N i)) ∧
        guardedHostMean (physicalCompleteOffers N) (good N) (fun G=>
          ∑ e∈G.toFinset,|infinite N i b G e-finite N i b G e|)
          i 0 (physicalCompleteGraph N)≤U N i*((9*Real.exp 4)*(2:ℝ)⁻¹^(J₀ N i)*(h N i)^2))
    (hSum : Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),
      (2*c N i/m N i)*(q N i*(r N i+l N i)+
        (U N i*((3*Real.exp 2)*h N i*η N i)+
          U N i*((12*Real.exp 1)*M N i*degreeGateNormHorizon (h N i))+
          U N i*((9*Real.exp 4)*(2:ℝ)⁻¹^(J₀ N i)*(h N i)^2))))/(N:ℝ)^(3/2:ℝ))
      atTop (𝓝 0))
    (hGuard : Tendsto (fun N=>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood (good N) 0 (physicalCompleteGraph N) w))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      ((∑ i∈range (lowerCommonSteps N),∫ b in (0:ℝ)..1,
        let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z
        (1-b)*offNativeRetainedDialScore N (depth N i) G (A N i G) (K N i G) b)
        < -(ε*(N:ℝ)^(3/2:ℝ))))) atTop (𝓝 0) := by
  let B (N i : ℕ) := U N i*((3*Real.exp 2)*h N i*η N i)+
    U N i*((12*Real.exp 1)*M N i*degreeGateNormHorizon (h N i))+
    U N i*((9*Real.exp 4)*(2:ℝ)⁻¹^(J₀ N i)*(h N i)^2)
  let E (N i : ℕ) (b : ℝ) (G : Graph) :=
    ∑ e∈G.toFinset,|(real N i b G e-admitted N i b G e)+
      (admitted N i b G e-relaxed N i b G e)+(infinite N i b G e-finite N i b G e)|
  refine off_short_injective_actual_from_port_costs good depth A K c m q r l B R L E
    ?_ hSum hGuard ε hε
  filter_upwards [hLocal] with N hN
  intro i hi
  obtain ⟨hc,hm,hq,hA,hK,hC,hB⟩ := hN i hi
  refine ⟨hc,hm,hq,hA,hK,hC,?_⟩
  intro b hb
  obtain ⟨hRead,hR,hL,hCal,hReject,hTail⟩ := hB b hb
  refine ⟨hRead,hR,hL,?_⟩
  exact off_short_stopped_three_root_debts N i (good N)
    (real N i b) (admitted N i b) (relaxed N i b) (infinite N i b) (finite N i b)
    _ _ _ hCal hReject hTail

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
