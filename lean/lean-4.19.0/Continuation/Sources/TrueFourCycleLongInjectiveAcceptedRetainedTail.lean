module

public import TrueFourCycleLongInjectiveAcceptedRetainedSchedule
public import TrueFourCycleLongInjectiveJointGuard
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal BigOperators Topology Interval
noncomputable section

def longInjectiveRetainedGradientGuard
    (a C : ℝ) (grad : ℕ→ℕ→Graph→Edge→ℝ) (N i : ℕ) (G : Graph) : Prop :=
  longInjectiveAcceptedRetainedGuard a N i G ∧
    ∀ e∈G,|grad N i G e|≤C*(N:ℝ)^(1/2-longInjectiveGradGain)

def longInjectiveNativeRetainedAcceptedDebt
    (N B L : ℕ) (base : Offer) (depth : ℕ→ℕ) (grad : ℕ→Graph→Edge→ℝ)
    (w : PrefixTrace (lowerCommonSteps N)) : ℝ :=
  ∑ i∈range (lowerCommonSteps N),∫ b in (0:ℝ)..1,
    let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
    let A := longInjectiveActualSelectedRootRoster N (depth i) B L
      (longInjectiveMiddleLogCut N 10) G base
    (1-b)*offNativeRetainedDialScore N (depth i) G A (grad i G) b

/-- The actual retained positive-trunk ordinary long sector has
vanishing one-sided debt, on one original same-H trace guard. Both
the width and minimum depths are deterministic before the full rank.
The supplied guard is about the actual gradient, not a model degree
or an independence claim. The root fork and medium/deep sectors are
separate. -/
theorem longInjective_native_retained_accepted_lower_tail
    {a v C : ℝ} (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hV : 5*v<longInjectiveGamma)
    (hVG : longInjectiveSlack+4*v<3*longInjectiveGradGain/8)
    (hVS : v≤longInjectiveGradGain/32) (hC : 0≤C)
    (B : ℕ) (base : Offer) (grad : ℕ→ℕ→Graph→Edge→ℝ)
    (hGuard : Tendsto (fun N=>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood (longInjectiveRetainedGradientGuard a C grad N) 0
        (physicalCompleteGraph N) w))) atTop (𝓝 0)) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ D : ℕ→ℕ→ℕ,∀ depth : ℕ→ℕ→ℕ,(∀ N i,D N i≤depth N i) →
      ∀ ε : ℝ,0<ε →
      Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun w=>decide
        (longInjectiveNativeRetainedAcceptedDebt N B L base (depth N) (grad N) w <
          -(ε*(N:ℝ)^(3/2:ℝ))))) atTop (𝓝 0) := by
  obtain ⟨L₀,hBound⟩ := longInjective_actual_retained_schedule ha haε hv hV hVG hVS B
  refine ⟨L₀,?_⟩
  intro L hL
  obtain ⟨D,hBound⟩ := hBound L hL
  refine ⟨D,?_⟩
  intro depth hDepth ε hε
  let good := longInjectiveRetainedGradientGuard a C grad
  let A (N i : ℕ) (G : Graph) := longInjectiveActualSelectedRootRoster N (depth N i)
    B L (longInjectiveMiddleLogCut N 10) G base
  have hG : 0<longInjectiveGradGain := longInjective_exponents.1.trans longInjective_exponents.2.1
  apply longInjective_native_retained_lower_from_unequal_gains longInjectiveGradGain
    (longInjectiveGradGain/2) C (by linarith) hC good depth A grad hGuard _ _ ε hε
  · filter_upwards [eventually_longInjective_degree_numbers 1] with N hN
    intro i hi G hG
    let z : TrackingState := ⟨G,i,fun _=>0,fun _=>0⟩
    obtain ⟨hi',hz,hzS⟩ := (sharedBFLBeforeStrips_iff N canonicalBFLM longInjectiveGamma z).mp hG.1.2.2.1
    have hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset :=
      fun e he=>List.mem_toFinset.mpr (hG.1.1.subset (List.mem_toFinset.mp he))
    exact ⟨hi',hz,hzS,(hN i hi').1.2,
      longInjective_actual_selected_has_root N (depth N i) B L (longInjectiveMiddleLogCut N 10)
        G base hComp,hG.2⟩
  · filter_upwards [hBound] with N hN
    intro i hi G hG b hb e he
    exact hN i G hG.1 (depth N i) (hDepth N i) base ⟨e,List.mem_toFinset.mpr he⟩ b hb
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
