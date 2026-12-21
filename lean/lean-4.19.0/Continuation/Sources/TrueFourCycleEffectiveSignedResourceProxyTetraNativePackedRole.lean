module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeRolePermute
public import TrueFourCycleNativeTetraPackedComparison
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

theorem effective_tetra_packed_read_role_permute (p : Equiv.Perm (Fin 3))
    (mark : Fin 3→ℝ) (life : TetraPortKey→ℝ) (i : Fin 3) (t : ℝ) :
    packedTetraRead (mark ∘ p) (life ∘ effectiveTetraPermute p) i t =
      packedTetraRead mark life (p i) t := by
  unfold packedTetraRead
  rw [effective_tetra_winner_role_permute]
  rfl

theorem effective_tetra_packed_active_role_permute (μ : TetraPortKey→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] (p : Equiv.Perm (Fin 3)) (τ : Fin 3→ℝ) :
    let μ' := fun e=>μ (effectiveTetraPermute p e)
    let M := Measure.pi (fun _ : Fin 3=>clockMeasure)
    tetraPackedActivePassive (M.prod (Measure.pi μ)) p τ =
      tetraPackedActivePassive (M.prod (Measure.pi μ')) id τ := by
  intro μ' M
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let P := (MeasurableEquiv.piCongrLeft (fun _ : Fin 3=>ℝ) p).symm
  let Q := (MeasurableEquiv.piCongrLeft (fun _ : TetraPortKey=>ℝ) (effectiveTetraPermute p)).symm
  let E := P.prodCongr Q
  haveI : IsProbabilityMeasure (PriorityClockLaw.clockMeasure (I:=Fin 3) clockMeasure) :=
    by unfold PriorityClockLaw.clockMeasure; infer_instance
  have hMP : MeasurePreserving E (M.prod (Measure.pi μ)) (M.prod (Measure.pi μ')) :=
    ((PriorityClockLaw.exchangeable clockMeasure p).symm).prod
      (effective_tetra_life_role_permute_preserving p μ)
  have hZ (j : Fin 3) (z : TetraGreedyTape) :
      packedTetraRead (E z).1 (E z).2 j (τ j) =
        packedTetraRead z.1 z.2 (p j) (τ j) :=
    effective_tetra_packed_read_role_permute p z.1 z.2 j (τ j)
  unfold tetraPackedActivePassive
  dsimp only [id_eq]
  rw [←hMP.integral_comp' (fun z=>packedTetraRead z.1 z.2 0 (τ 0)*
    (packedTetraRead z.1 z.2 1 (τ 1)*packedTetraRead z.1 z.2 2 (τ 2))),
    ←hMP.integral_comp' (fun z=>packedTetraRead z.1 z.2 0 (τ 0)),
    ←hMP.integral_comp' (fun z=>packedTetraRead z.1 z.2 1 (τ 1)*packedTetraRead z.1 z.2 2 (τ 2))]
  simp_rw [hZ]

#print axioms effective_tetra_packed_active_role_permute
end
end JSP960.TrueFourCycle

