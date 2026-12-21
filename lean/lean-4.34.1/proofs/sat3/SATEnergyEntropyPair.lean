module

public import SATEnergyEntropyRecovery
public import SATReverseActualEdgeBits
@[expose] public section

/-! Whole edge entropy in terms of the physical socket probabilities. -/
noncomputable section
open scoped Classical Topology MeasureTheory ENNReal ProbabilityTheory
open MeasureTheory Filter ProbabilityTheory
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge

theorem bit_given_base {A B : Type} [mA : MeasurableSpace A] [MeasurableSpace B]
    (M : Measure A) [IsProbabilityMeasure M] (K : Kernel A B) [IsMarkovKernel K]
    (s : Set B) (hs : MeasurableSet s) :
    (M ⊗ₘ K)[(Prod.snd ⁻¹' s).indicator (fun _ => (1:ℝ)) |
      mA.comap (Prod.fst : A × B → A)] =ᵐ[M ⊗ₘ K] fun w => (K w.1).real s := by
  have hm : Measurable (fun a => (K a).real s) := (K.measurable_coe hs).ennreal_toReal
  have h : MeasurableSet (Prod.snd ⁻¹' s : Set (A × B)) := hs.preimage measurable_snd
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le
    ((integrable_const _).indicator h) (fun u _ _ => ?_) ?_
    ((hm.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable)).symm
  · apply Integrable.integrableOn
    refine (integrable_const (1:ℝ)).mono'
      ((hm.comp measurable_fst).aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by
      rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · rintro _ ⟨u,hu,rfl⟩ _
    simp only [Function.comp_apply]
    rw [←setIntegral_map hu hm.aestronglyMeasurable measurable_fst.aemeasurable,
      show (M ⊗ₘ K).map Prod.fst = M from Measure.fst_compProd M K,
      integral_indicator h,Measure.restrict_restrict h,setIntegral_const,
      smul_eq_mul,mul_one,Set.inter_comm]
    change (∫ a in u, (K a s).toReal ∂M) = ((M ⊗ₘ K) (u ×ˢ s)).toReal
    rw [integral_toReal (K.measurable_coe hs).aemeasurable (ae_of_all _ fun a => measure_lt_top _ _),
        Measure.compProd_apply_prod hu hs]

def socketMass (p : BareTriple) (i : Bool × Bool) : ℝ :=
  (clauseLegalMeasure p).real (variableBitEvent i.1 ×ˢ clauseBitEvent i.2)

theorem whole_prediction :
    Prediction.predict rootedClauseWarningLaw colour wholeEdge =ᵐ[rootedClauseWarningLaw]
      (fun w => socketMass w.1) := by
  have h (i : Bool × Bool) : rootedClauseWarningLaw[colour i | wholeEdge] =ᵐ[rootedClauseWarningLaw]
      fun w => socketMass w.1 i := by
    let s := variableBitEvent i.1 ×ˢ clauseBitEvent i.2
    have hs := (variableBitEvent_measurable i.1).prod (clauseBitEvent_measurable i.2)
    have he : colour i = (Prod.snd ⁻¹' s : Set LiteralEdgeWorld).indicator (fun _ => (1:ℝ)) := by
      funext w
      simp [colour,literalEdgeBits,Prod.ext_iff,s,Set.indicator,variableBitEvent,clauseBitEvent]
    rw [he]
    exact bit_given_base clauseBareLaw clauseLegalMeasure s hs
  filter_upwards [ae_all_iff.mpr h] with w hw using funext hw

theorem socketMass_meas : Measurable socketMass := by
  apply Measurable.of_eval
  intro i
  exact (clauseLegalMeasure.measurable_coe
    ((variableBitEvent_measurable i.1).prod (clauseBitEvent_measurable i.2))).ennreal_toReal

theorem physical_four_entropy :
    Tendsto (fun n => H rootedClauseWarningLaw
      (Prediction.predict rootedClauseWarningLaw colour (bareFilter n))) atTop
      (𝓝 (H clauseBareLaw socketMass)) := by
  have h : H rootedClauseWarningLaw
      (Prediction.predict rootedClauseWarningLaw colour wholeEdge) = H clauseBareLaw socketMass := by
    unfold H
    rw [←rootedClauseBare_preserved,
      integral_map measurable_fst.aemeasurable
        (show Measurable (fun x => hrow (socketMass x)) from hrow_cont.measurable.comp socketMass_meas).aestronglyMeasurable]
    exact integral_congr_ae (whole_prediction.mono fun w hw => congrArg hrow hw)
  rw [←h]
  exact edge_entropy_recovered

#print axioms physical_four_entropy
end Response.SATModel.ReverseReport.Cavity
