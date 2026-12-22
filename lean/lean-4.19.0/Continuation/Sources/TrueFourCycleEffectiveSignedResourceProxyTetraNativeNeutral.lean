module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativePair
public import TrueFourCycleEffectiveSignedResourceProxyTetraNativePackedRole
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

theorem effective_tetra_native_passive_zero_read_ae
    (μ : TetraPortKey→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (i : Fin 3) (hLife : μ (.inl i) (Ioi (0:ℝ))=1) :
    ∀ᵐ z : EffectiveProxyPackedTetra ∂effectiveTetraPackedLaw μ,
      packedTetraRead z.1 z.2 i 0=1 := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hmOne : ∀ᵐ m : Fin 3→ℝ ∂(Measure.pi (fun _ : Fin 3=>clockMeasure)),0 ≤ m i := by
    filter_upwards [iid_clock_coordinates_unit (I:=Fin 3)] with m hm
    exact (hm i).1.le
  have hdOne : ∀ᵐ d : TetraPortKey→ℝ ∂Measure.pi μ,0<d (.inl i) :=
    Measure.tendsto_eval_ae_ae (μ:=μ) (i:=.inl i)
      ((ae_iff_measure_eq (measurableSet_Ioi.nullMeasurableSet)).mpr (by
        rw [measure_univ]
        change μ (.inl i) (Set.Ioi 0) = 1
        exact hLife))
  have hMark : ∀ᵐ z : EffectiveProxyPackedTetra ∂effectiveTetraPackedLaw μ,0 ≤ z.1 i := by
    have hM : MeasurableSet {z : EffectiveProxyPackedTetra|0 ≤ z.1 i} :=
      measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_fst)
    exact (Measure.ae_prod_iff_ae_ae hM).2 (hmOne.mono (fun _ h=>Filter.Eventually.of_forall (fun _=>h)))
  have hDeath : ∀ᵐ z : EffectiveProxyPackedTetra ∂effectiveTetraPackedLaw μ,0<z.2 (.inl i) := by
    have hM : MeasurableSet {z : EffectiveProxyPackedTetra|0<z.2 (.inl i)} :=
      measurableSet_lt measurable_const ((measurable_pi_apply (.inl i : TetraPortKey)).comp measurable_snd)
    exact (Measure.ae_prod_iff_ae_ae hM).2 (Filter.Eventually.of_forall (fun _=>hdOne))
  filter_upwards [hMark,hDeath] with z hmark hdeath
  simp [packedTetraRead,hdeath,not_lt.mpr hmark,pathBoolWeight]

theorem effective_tetra_native_passive_zero_equals_pair
    (μ : TetraPortKey→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (s : ℝ) (hLife : μ (.inl 2) (Ioi (0:ℝ))=1) :
    let τ : Fin 3→ℝ := ![s,s,0]
    tetraPackedActivePassive (effectiveTetraPackedLaw μ) id τ =
      effectiveTetraNativeMoment μ τ {0,1} -
      effectiveTetraNativeMoment μ τ {0}*effectiveTetraNativeMoment μ τ {1} := by
  intro τ
  have h01 : (0:Fin 3)∉({1}:Finset (Fin 3)) := by decide
  have hZero := effective_tetra_native_passive_zero_read_ae μ 2 hLife
  have h3 : (∫ z,packedTetraRead z.1 z.2 0 s * (packedTetraRead z.1 z.2 1 s *
      packedTetraRead z.1 z.2 2 0) ∂effectiveTetraPackedLaw μ)=
      ∫ z,packedTetraRead z.1 z.2 0 s * packedTetraRead z.1 z.2 1 s ∂effectiveTetraPackedLaw μ := by
    apply integral_congr_ae
    filter_upwards [hZero] with z hz
    rw [hz,mul_one]
  have h2 : (∫ z,packedTetraRead z.1 z.2 1 s *
      packedTetraRead z.1 z.2 2 0 ∂effectiveTetraPackedLaw μ)=
      ∫ z,packedTetraRead z.1 z.2 1 s ∂effectiveTetraPackedLaw μ := by
    apply integral_congr_ae
    filter_upwards [hZero] with z hz
    rw [hz,mul_one]
  simp only [tetraPackedActivePassive,effectiveTetraNativeMoment,Finset.prod_insert h01,
    Finset.prod_singleton,id_eq]
  change (∫ z,packedTetraRead z.1 z.2 0 s*(packedTetraRead z.1 z.2 1 s*
      packedTetraRead z.1 z.2 2 0) ∂effectiveTetraPackedLaw μ) - _*(
    ∫ z,packedTetraRead z.1 z.2 1 s*packedTetraRead z.1 z.2 2 0
      ∂effectiveTetraPackedLaw μ) = _
  rw [h3,h2]
  rfl

theorem effective_tetra_native_packed_neutral_phase (μ : TetraPortKey→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] (p : Equiv.Perm (Fin 3)) {D v : ℝ}
    (hD : 0<D) (hv : 0≤v) (hs : effectiveLinkPhysicalTime D v∈Icc (0:ℝ) 1)
    (hLife : μ (.inl (p 2)) (Ioi (0:ℝ))=1)
    (hCont : ∀ e,ContinuousOn (offLifetimeTail (μ e)) (Icc 0 1))
    (hQ : ∀ e,∀ s∈Icc (0:ℝ) 1,
      0<offLifetimeTail (μ e) s ∧ offLifetimeTail (μ e) s≤2*effectiveProxySafeProfile D s) :
    |tetraPackedActivePassive (effectiveTetraPackedLaw μ) p
      ![effectiveLinkPhysicalTime D v,effectiveLinkPhysicalTime D v,0]|≤(512/D^2)*Real.exp (-v) := by
  let μ' := fun e=>μ (effectiveTetraPermute p e)
  let s := effectiveLinkPhysicalTime D v
  rw [show tetraPackedActivePassive (effectiveTetraPackedLaw μ) p _ =
      tetraPackedActivePassive (effectiveTetraPackedLaw μ') id _ from
    effective_tetra_packed_active_role_permute μ p _]
  rw [effective_tetra_native_passive_zero_equals_pair μ' s hLife]
  exact effective_tetra_native_pair_covariance_phase μ' ![s,s,0]
    (show (0:Fin 3)≠1 by decide) hD hv rfl rfl
    (fun i=>by fin_cases i <;> first | exact hs | exact ⟨le_rfl,zero_le_one⟩)
    (fun e=>hCont _) (fun e=>hQ _)

#print axioms effective_tetra_native_packed_neutral_phase
end
end JSP960.TrueFourCycle

