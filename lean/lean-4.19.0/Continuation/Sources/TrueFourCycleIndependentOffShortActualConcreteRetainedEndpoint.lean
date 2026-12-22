module

public import TrueFourCycleIndependentOffShortActualGlobalWidth
public import TrueFourCycleIndependentOffShortInjectiveTailThreeNativeCosts
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology Interval
noncomputable section

def offShortActualHostDebt (N i d B L J : ℕ) (base : Offer)
    (dial : ℝ) (j : Fin 3) (G : Graph) : ℝ :=
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  if hSort : ∀ f : CutEdge G,f.val.1≤f.val.2 then
    ∑ e : CutEdge G, |if j=0 then offShortActualRootRelativeDebt N d B L J G base e hSort dial h
      else if j=1 then offShortActualRootRelaxationDebt N d B L J G base e hSort h
      else offShortActualRootKernelTail N d L J G h e|
  else 0

def offShortActualEndpointBudget
    (N i : ℕ) (transport port η M : ℝ) (J₀ : ℕ) : ℝ :=
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  degreeGateModelQ h 1*transport +
    port*((3*Real.exp 2)*h*η+(12*Real.exp 1)*M*degreeGateNormHorizon h+
      (9*Real.exp 4)*(2:ℝ)⁻¹^J₀*h^2)

def OffShortActualStoppedInputs
    (v : ℝ) (B L : ℕ) (base : Offer)
    (depth J J₀ : ℕ→ℕ→ℕ) (good : ℕ→ℕ→Graph→Prop)
    (K : ℕ→ℕ→Graph→Edge→ℝ) (c m transport port η M : ℕ→ℕ→ℝ)
    : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ i<lowerCommonSteps N,
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      0≤c N i ∧ 0< m N i ∧ 0≤degreeGateNormHorizon h ∧ 0≤degreeGateModelQ h 1 ∧
      (∀ G,good N i G→ offDeepWheelGood N i G ∧ ∀ f : CutEdge G,f.val.1≤f.val.2) ∧
      (∀ G,good N i G→∀ e∈G.toFinset,|K N i G e|≤c N i) ∧
      (∀ G,good N i G→m N i≤((liveProposals (physicalCompleteOffers N) G).card:ℝ)) ∧
      guardedHostMean (physicalCompleteOffers N) (good N)
        (offShortActualTransportWidth N (depth N i) L v h) i 0 (physicalCompleteGraph N)≤transport N i ∧
      ∀ dial∈Icc (0:ℝ) 1,
        guardedHostMean (physicalCompleteOffers N) (good N)
          (offShortActualHostDebt N i (depth N i) B L (J N i) base dial 0) i 0
          (physicalCompleteGraph N)≤port N i*((3*Real.exp 2)*h*η N i) ∧
        guardedHostMean (physicalCompleteOffers N) (good N)
          (offShortActualHostDebt N i (depth N i) B L (J N i) base dial 1) i 0
          (physicalCompleteGraph N)≤port N i*((12*Real.exp 1)*M N i*degreeGateNormHorizon h) ∧
        guardedHostMean (physicalCompleteOffers N) (good N)
          (offShortActualHostDebt N i (depth N i) B L (J N i) base dial 2) i 0
          (physicalCompleteGraph N)≤port N i*((9*Real.exp 4)*(2:ℝ)⁻¹^(J₀ N i)*h^2)

/-- The absolute signed host score at a fixed dial. -/
theorem off_short_actual_injective_retained_dial_price
    (v : ℝ) (hv : 0<v) (B L : ℕ) (base : Offer)
    (depth J J₀ : ℕ→ℕ→ℕ) (good : ℕ→ℕ→Graph→Prop)
    (K : ℕ→ℕ→Graph→Edge→ℝ) (c m transport port η M : ℕ→ℕ→ℝ)
    (hStopped : OffShortActualStoppedInputs v B L base depth J J₀ good K c m transport port η M) :
    ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,∀ b∈Icc (0:ℝ) 1,
      guardedHostMean (physicalCompleteOffers N) (good N)
        (fun G=>|offNativeRetainedDialScore N (depth N i) G
          (offShortActualAllRootRoster N (depth N i) B L (J N i) G base) (K N i G) b|)
        i 0 (physicalCompleteGraph N)≤(2*c N i/m N i)*
          offShortActualEndpointBudget N i (transport N i) (port N i) (η N i) (M N i) (J₀ N i) := by
  let A (N i : ℕ) (G : Graph) := offShortActualAllRootRoster N (depth N i) B L (J N i) G base
  let W (N i : ℕ) := offShortActualEndpointBudget N i (transport N i) (port N i)
    (η N i) (M N i) (J₀ N i)
  filter_upwards [hStopped,off_short_actual_global_width_from_literal_readout hv] with N hN hRead
  intro i hi b hb
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  let R := offShortActualTransportWidth N (depth N i) L v h
  obtain ⟨hc,hm,hS,hq,hW,hGrad,hCard,hR,hCosts⟩ := hN i hi
  refine off_short_native_stopped_price_from_signed_width N i (depth N i) (good N)
    (A N i) (K N i) b (c N i) (m N i) (W N i)
    hc hm ?_ hGrad hCard ?_
  · intro G hg z hz
    have hSort := (hW G hg).2
    have hMem : z∈G.toFinset.attach.biUnion (fun e=>
        offShortActualRootRoster N (depth N i) B L (J N i) G base e hSort) := by
      simpa only [A,offShortActualAllRootRoster,dite_eq_left hSort] using hz
    obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hMem
    obtain ⟨τ,_,hτ⟩ := Finset.mem_biUnion.mp he
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hτ
    rw [(off_short_native_one_cell_keys N (depth N i) k B L (J N i) G base τ e hSort hk).1]
    exact e.property
  · let dial := b
    let E (j : Fin 3) := offShortActualHostDebt N i (depth N i) B L (J N i) base dial j
    obtain ⟨hCal,hRelax,hTail⟩ := hCosts dial hb
    refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N) (good N) _
      (fun G=>degreeGateModelQ h 1*R G+E 0 G+E 1 G+E 2 G)
      0 i (physicalCompleteGraph N) (fun G hg=>?_)).trans ?_
    · have hg' : good N i G := by simpa using hg
      obtain ⟨hWheel,hSort⟩ := hW G hg'
      have hRow := hRead i G hWheel (depth N i) B L (J N i) base hSort dial hS hq
      refine hRow.trans ?_
      dsimp only [E,offShortActualHostDebt,h]
      simp only [dite_eq_left hSort,Fin.isValue,show (1:Fin 3)≠0 by decide,
        show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,ite_false,ite_true]
      conv_rhs => rw [add_assoc,add_assoc]
      apply add_le_add_right
      rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro e _
      rw [← add_assoc]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    · rw [degree_gate_guarded_mean_add,degree_gate_guarded_mean_add,degree_gate_guarded_mean_add,guardedHostMean_mul]
      refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hR hq) hCal) hRelax) hTail).trans_eq ?_
      dsimp only [W,offShortActualEndpointBudget,h]
      ring

/-- Concrete actual retained-row endpoint. The only estimates required
are the four stated stopped moments on the same physical accepted law
and the deterministic row/gradient bounds; there is no hField or
original-roster identification hypothesis. -/
theorem off_short_actual_injective_retained_one_sided
    (v : ℝ) (hv : 0<v) (B L : ℕ) (base : Offer)
    (depth J J₀ : ℕ→ℕ→ℕ) (good : ℕ→ℕ→Graph→Prop)
    (K : ℕ→ℕ→Graph→Edge→ℝ) (c m transport port η M : ℕ→ℕ→ℝ)
    (hStopped : OffShortActualStoppedInputs v B L base depth J J₀ good K c m transport port η M)
    (hSum : Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),
      (2*c N i/m N i)*offShortActualEndpointBudget N i (transport N i) (port N i)
        (η N i) (M N i) (J₀ N i))/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0))
    (hGuard : Tendsto (fun N=>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood (good N) 0 (physicalCompleteGraph N) w))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      ((∑ i∈range (lowerCommonSteps N),∫ b in (0:ℝ)..1,
        let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z
        (1-b)*offNativeRetainedDialScore N (depth N i) G
          (offShortActualAllRootRoster N (depth N i) B L (J N i) G base) (K N i G) b)
        < -(ε*(N:ℝ)^(3/2:ℝ))))) atTop (𝓝 0) := by
  exact off_short_native_retained_lower_tail good depth
    (fun N i G=>offShortActualAllRootRoster N (depth N i) B L (J N i) G base) K _
    (off_short_actual_injective_retained_dial_price v hv B L base depth J J₀ good K c m transport port η M
      hStopped) hSum hGuard ε hε

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
