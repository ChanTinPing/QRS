module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeReadMass
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset JSP960.BookPrivateCavity JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem effective_tetra_native_winner_ae_disjoint (μ : TetraPortKey→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] (τ : Fin 3→ℝ) {i j : Fin 3} (hij : i≠j) :
    let Ω : Measure EffectiveProxyPackedTetra :=
      (Measure.pi (fun _ : Fin 3=>clockMeasure)).prod (Measure.pi μ)
    AEDisjoint Ω (effectiveTetraNativeWinnerEvent τ i) (effectiveTetraNativeWinnerEvent τ j) := by
  intro Ω
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have hZ : (Measure.pi fun _ : Fin 3=>clockMeasure) {m : Fin 3→ℝ | m i=m j}=0 :=
    PriorityClockLaw.tie_null clockMeasure hij
  change Ω (_∩_)=0
  apply measure_mono_null (t:=({m : Fin 3→ℝ|m i=m j} ×ˢ univ))
  · intro w hw
    refine ⟨?_,mem_univ _⟩
    obtain ⟨A,B⟩ := hw
    exact le_antisymm (A.1.2 _ B.1.1) (B.1.2 _ A.1.1)
  · unfold Ω
    rw [Measure.prod_prod,hZ,zero_mul]

theorem effective_tetra_native_read_moment (μ : TetraPortKey→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] (J : Finset (Fin 3)) (τ : Fin 3→ℝ)
    (hp : ∀ i∈J,μ (.inl i) (Ioi (τ i))≠0) :
    let Ω : Measure EffectiveProxyPackedTetra :=
      (Measure.pi (fun _ : Fin 3=>clockMeasure)).prod (Measure.pi μ)
    let E := (univ : Set (Fin 3→ℝ)) ×ˢ (Set.univ.pi (effectiveTetraSeedBox J τ))
    let ΩJ := (Ω E)⁻¹ • Ω.restrict E
    (∫ w,∏ i∈J,packedTetraRead w.1 w.2 i (τ i) ∂Ω) =
      (∏ i∈J,offLifetimeTail (μ (.inl i)) (τ i))*
      (1-∑ i∈J,ΩJ.real (effectiveTetraNativeWinnerEvent τ i)) := by
  intro Ω E ΩJ
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hΩ : IsProbabilityMeasure Ω := by unfold Ω; infer_instance
  have hPos : 0<∏ i∈J, offLifetimeTail (μ (.inl i)) (τ i) :=
    Finset.prod_pos (fun i hi=>ENNReal.toReal_pos (hp i hi) (measure_ne_top _ _))
  have hSeed := effective_tetra_native_seed_mass μ J τ
  have h0 : Ω (⋂ i∈J,effectiveTetraNativeSeedEvent τ i)≠0 := by
    intro h
    change Ω.real _ = _ at hSeed
    rw [Measure.real,h,ENNReal.toReal_zero] at hSeed
    exact hPos.ne' hSeed.symm
  rw [effective_tetra_native_packed_read_mass]
  have h := effective_tetra_read_moment_ae Ω J (effectiveTetraNativeSeedEvent τ) (effectiveTetraNativeWinnerEvent τ)
    (fun i _=>effective_tetra_native_seed_event_measurable τ i)
    (fun i _=>effective_tetra_native_winner_event_measurable τ i)
    (fun _ _ _ _ hij=>effective_tetra_native_winner_ae_disjoint μ τ hij) h0
  rw [h,hSeed,effective_tetra_native_seed_box_eq]

#print axioms effective_tetra_native_read_moment
end
end JSP960.TrueFourCycle

