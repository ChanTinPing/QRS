module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeConditionalWinner
public import TrueFourCycleEffectiveSignedResourceProxyTetraReadMomentAE
public import TrueFourCycleEffectiveProbeSignedExpansion
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

abbrev EffectiveProxyPackedTetra := (Fin 3→ℝ)×(TetraPortKey→ℝ)

def effectiveTetraNativeSeedEvent (τ : Fin 3→ℝ) (i : Fin 3) : Set EffectiveProxyPackedTetra :=
  {z | τ i<z.2 (.inl i)}

def effectiveTetraNativeWinnerEvent (τ : Fin 3→ℝ) (i : Fin 3) : Set EffectiveProxyPackedTetra :=
  {z | winsGate tetraGreedyResources z.1 z.2 i ∧ z.1 i<τ i}

theorem effective_tetra_native_seed_event_measurable (τ : Fin 3→ℝ) (i : Fin 3) :
    MeasurableSet (effectiveTetraNativeSeedEvent τ i) :=
  measurableSet_lt measurable_const
    ((measurable_pi_apply (.inl i : TetraPortKey)).comp measurable_snd)

theorem effective_tetra_native_winner_event_measurable (τ : Fin 3→ℝ) (i : Fin 3) :
    MeasurableSet (effectiveTetraNativeWinnerEvent τ i) := by
  have hM (j : Fin 3) : Measurable (fun z : EffectiveProxyPackedTetra=>z.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hD (e : TetraPortKey) : Measurable (fun z : EffectiveProxyPackedTetra=>z.2 e) :=
    (measurable_pi_apply e).comp measurable_snd
  have hL (j : Fin 3) : MeasurableSet {z : EffectiveProxyPackedTetra|liveGate tetraGreedyResources z.1 z.2 j} := by
    unfold liveGate
    have he : {z : EffectiveProxyPackedTetra|∀ e∈tetraGreedyResources j,z.1 j<z.2 e} =
        ⋂ e : ↑(tetraGreedyResources j),{z : EffectiveProxyPackedTetra|z.1 j<z.2 e.val} := by
      ext z
      simp
    rw [he]
    exact MeasurableSet.iInter (fun e=>measurableSet_lt (hM j) (hD e.val))
  have hW : {z : EffectiveProxyPackedTetra|winsGate tetraGreedyResources z.1 z.2 i} =
      {z : EffectiveProxyPackedTetra|liveGate tetraGreedyResources z.1 z.2 i} ∩
      ⋂ j,({z : EffectiveProxyPackedTetra|liveGate tetraGreedyResources z.1 z.2 j}ᶜ ∪
        {z : EffectiveProxyPackedTetra|z.1 i≤z.1 j}) := by
    ext z
    simp [winsGate,imp_iff_not_or]
  unfold effectiveTetraNativeWinnerEvent
  simp only [ofPred_and]
  rw [hW]
  exact ((hL i).inter (MeasurableSet.iInter (fun j=>(hL j).compl.union
    (measurableSet_le (hM i) (hM j))))).inter (measurableSet_lt (hM i) measurable_const)

theorem effective_tetra_native_seed_box_eq (J : Finset (Fin 3)) (τ : Fin 3→ℝ) :
    (⋂ i∈J,effectiveTetraNativeSeedEvent τ i) =
      (univ : Set (Fin 3→ℝ)) ×ˢ (Set.univ.pi (effectiveTetraSeedBox J τ)) := by
  ext ⟨m,z⟩
  simp only [mem_iInter,effectiveTetraNativeSeedEvent,mem_ofPred_eq,mem_prod,mem_univ,
    true_and,mem_univ_pi]
  constructor
  · intro h e
    rcases e with i|i
    · by_cases hi : i∈J
      · simpa [effectiveTetraSeedBox,hi] using h i hi
      · simp [effectiveTetraSeedBox,hi]
    · simp [effectiveTetraSeedBox]
  · intro h i hi
    simpa [effectiveTetraSeedBox,hi] using h (.inl i)

theorem effective_tetra_native_seed_mass (μ : TetraPortKey→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] (J : Finset (Fin 3)) (τ : Fin 3→ℝ) :
    let Ω : Measure EffectiveProxyPackedTetra :=
      (Measure.pi (fun _ : Fin 3=>clockMeasure)).prod (Measure.pi μ)
    Ω.real (⋂ i∈J,effectiveTetraNativeSeedEvent τ i)=∏ i∈J,offLifetimeTail (μ (.inl i)) (τ i) := by
  intro Ω
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  rw [effective_tetra_native_seed_box_eq]
  unfold Ω Measure.real
  rw [Measure.prod_prod,measure_univ,one_mul,Measure.pi_pi,ENNReal.toReal_prod,Fintype.prod_sum_type]
  simp only [effectiveTetraSeedBox,Sum.elim_inr,measure_univ,ENNReal.toReal_one,Finset.prod_const_one,mul_one]
  simp only [Sum.elim_inl,apply_ite,measure_univ,ENNReal.toReal_one]
  rw [←Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rfl

#print axioms effective_tetra_native_winner_event_measurable
#print axioms effective_tetra_native_seed_mass
end
end JSP960.TrueFourCycle

