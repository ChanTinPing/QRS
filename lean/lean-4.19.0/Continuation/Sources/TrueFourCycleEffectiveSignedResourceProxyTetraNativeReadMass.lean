module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeMomentEvents
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

theorem effective_tetra_native_packed_read_indicator (τ : Fin 3→ℝ) (i : Fin 3)
    (w : EffectiveProxyPackedTetra) :
    packedTetraRead w.1 w.2 i (τ i) =
      effectiveProbeEventWeight (effectiveTetraNativeSeedEvent τ i\effectiveTetraNativeWinnerEvent τ i) w := by
  unfold packedTetraRead
  refine effective_bool_eq_event_weight _ _ _ ?_
  change (τ i<w.2 (.inl i) ∧ ¬(winsGate tetraGreedyResources w.1 w.2 i ∧ w.1 i<τ i)) ↔ _
  exact decide_eq_true_iff.symm

theorem effective_tetra_native_packed_read_prod_indicator (J : Finset (Fin 3))
    (τ : Fin 3→ℝ) (w : EffectiveProxyPackedTetra) :
    (∏ i∈J,packedTetraRead w.1 w.2 i (τ i)) =
      (⋂ i∈J,(effectiveTetraNativeSeedEvent τ i\effectiveTetraNativeWinnerEvent τ i)).indicator (fun _=>1) w := by
  simp_rw [effective_tetra_native_packed_read_indicator,effectiveProbeEventWeight]
  by_cases h : ∀ i∈J,w∈effectiveTetraNativeSeedEvent τ i\effectiveTetraNativeWinnerEvent τ i
  · have h' : w∈⋂ i∈J,(effectiveTetraNativeSeedEvent τ i\effectiveTetraNativeWinnerEvent τ i) := by
      simpa only [mem_iInter] using h
    rw [Set.indicator_of_mem h']
    exact Finset.prod_eq_one (fun i hi=>ite_eq_left (h i hi))
  · push Not at h
    obtain ⟨i,hi,hBad⟩ := h
    have h' : w∉⋂ i∈J,(effectiveTetraNativeSeedEvent τ i\effectiveTetraNativeWinnerEvent τ i) := by
      simp only [mem_iInter]
      exact fun H=>hBad (H i hi)
    rw [Set.indicator_of_notMem h']
    exact Finset.prod_eq_zero hi (ite_eq_right hBad)

theorem effective_tetra_native_packed_read_mass (Ω : Measure EffectiveProxyPackedTetra)
    [IsFiniteMeasure Ω] (J : Finset (Fin 3)) (τ : Fin 3→ℝ) :
    (∫ w,∏ i∈J,packedTetraRead w.1 w.2 i (τ i) ∂Ω)=
      Ω.real (⋂ i∈J,(effectiveTetraNativeSeedEvent τ i\effectiveTetraNativeWinnerEvent τ i)) := by
  simp_rw [effective_tetra_native_packed_read_prod_indicator]
  let A := ⋂ i∈J,(effectiveTetraNativeSeedEvent τ i\effectiveTetraNativeWinnerEvent τ i)
  have hA : MeasurableSet A := MeasurableSet.biInter (Finset.countable_toSet J)
    (fun i _=>(effective_tetra_native_seed_event_measurable τ i).diff (effective_tetra_native_winner_event_measurable τ i))
  change (∫ w,A.indicator (fun _=>(1:ℝ)) w ∂Ω)=Ω.real A
  rw [MeasureTheory.integral_indicator hA]
  simp

#print axioms effective_tetra_native_packed_read_mass
end
end JSP960.TrueFourCycle

