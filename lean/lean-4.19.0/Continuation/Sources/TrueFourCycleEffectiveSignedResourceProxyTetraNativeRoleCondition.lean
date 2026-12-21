module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeRolePermute
public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeMomentEvents
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

/-- Relative conditional probability is transported as a ratio of the
two unchanged masses. Thus role changes can carry different μ and τ
as needed, rather than imposing any spurious exchangeability on them. -/
theorem effective_tetra_native_conditional_role_eq
    (μ : TetraPortKey→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (p : Equiv.Perm (Fin 3)) (J : Finset (Fin 3)) (τ : Fin 3→ℝ) (i : Fin 3) :
    let μ' := fun e=>μ (effectiveTetraPermute p e)
    let M := Measure.pi (fun _ : Fin 3=>clockMeasure)
    let Ω := M.prod (Measure.pi μ)
    let Ω' := M.prod (Measure.pi μ')
    let E := (univ : Set (Fin 3→ℝ)) ×ˢ (Set.univ.pi (effectiveTetraSeedBox J τ))
    let E' := (univ : Set (Fin 3→ℝ)) ×ˢ (Set.univ.pi (effectiveTetraSeedBox
      (J.map p.symm.toEmbedding) (τ ∘ p)))
    let ΩJ := (Ω E)⁻¹ • Ω.restrict E
    let ΩJ' := (Ω' E')⁻¹ • Ω'.restrict E'
    ΩJ.real (effectiveTetraNativeWinnerEvent τ (p i)) =
      ΩJ'.real (effectiveTetraNativeWinnerEvent (τ ∘ p) i) := by
  intro μ' M Ω Ω' E E' ΩJ ΩJ'
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let G := Prod.map (fun x : Fin 3→ℝ=>x ∘ p) (fun x : TetraPortKey→ℝ=>x ∘ effectiveTetraPermute p)
  have hMPmark : MeasurePreserving (fun x : Fin 3→ℝ=>x ∘ p) M M :=
    (PriorityClockLaw.exchangeable clockMeasure p).symm
  have hMP : MeasurePreserving G Ω Ω' :=
    hMPmark.prod (effective_tetra_life_role_permute_preserving p μ)
  have hMem (j : Fin 3) : j∈J.map p.symm.toEmbedding ↔ p j∈J := by
    constructor
    · intro hj
      obtain ⟨q,hq,he⟩ := mem_map.mp hj
      have h' : q=p j := by simpa using congrArg p he
      exact h' ▸ hq
    · intro hj
      exact mem_map.mpr ⟨p j,hj,by simp⟩
  have hB := effective_tetra_native_winner_event_measurable τ (p i)
  have hB' := effective_tetra_native_winner_event_measurable (τ ∘ p) i
  have hSE' : MeasurableSet E' := by
    rw [show E' = _ from (effective_tetra_native_seed_box_eq
      (J.map p.symm.toEmbedding) (τ ∘ p)).symm]
    exact MeasurableSet.biInter (Finset.countable_toSet _) (fun j _=>
      effective_tetra_native_seed_event_measurable (τ ∘ p) j)
  have hE' : G⁻¹'E'=E := by
    rw [show E' = _ from (effective_tetra_native_seed_box_eq
      (J.map p.symm.toEmbedding) (τ ∘ p)).symm,
      show E = _ from (effective_tetra_native_seed_box_eq J τ).symm]
    ext w
    simp only [Set.mem_preimage,mem_iInter,effectiveTetraNativeSeedEvent,mem_setOf_eq]
    change (∀ j∈J.map p.symm.toEmbedding,τ (p j)<w.2 (.inl (p j))) ↔ _
    constructor
    · intro H j hj
      obtain ⟨k,rfl⟩ := p.surjective j
      exact H k ((hMem k).mpr hj)
    · exact fun H j hj=>H (p j) ((hMem j).mp hj)
  have hBpre : G⁻¹'(effectiveTetraNativeWinnerEvent (τ ∘ p) i)=effectiveTetraNativeWinnerEvent τ (p i) := by
    ext w
    change (winsGate tetraGreedyResources (w.1 ∘ p) (w.2 ∘ effectiveTetraPermute p) i ∧ w.1 (p i)<τ (p i)) ↔
      (winsGate tetraGreedyResources w.1 w.2 (p i) ∧ w.1 (p i)<τ (p i))
    rw [effective_tetra_winner_role_permute]
  have hEpay : Ω' E'=Ω E := by
    rw [←hMP.map_eq,Measure.map_apply hMP.measurable hSE',hE']
  have hBpay : Ω' (effectiveTetraNativeWinnerEvent (τ ∘ p) i∩E') =
      Ω (effectiveTetraNativeWinnerEvent τ (p i)∩E) := by
    rw [←hMP.map_eq,Measure.map_apply hMP.measurable (hB'.inter hSE'),preimage_inter,hBpre,hE']
  unfold ΩJ ΩJ' Measure.real
  rw [Measure.smul_apply,Measure.smul_apply,Measure.restrict_apply hB,
    Measure.restrict_apply hB',hEpay,hBpay]

#print axioms effective_tetra_native_conditional_role_eq
end
end JSP960.TrueFourCycle

