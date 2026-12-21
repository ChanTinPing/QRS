module

public import SATEnergyActualRootWarningKernel
@[expose] public section

/-!
# Full mark histories disintegrated over the actual entire bare half

The conditional kernel does not redraw its argument. Its output is
a genuine complete marked history with *that same* bare half, and
the conditional root warning is exactly the Bernoulli field.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

def bareFromHistory (r : MarkedPath) : WholeHalf := (r 0).1

theorem bareFromHistory_measurable : Measurable bareFromHistory :=
  measurable_fst.comp (measurable_pi_apply 0)

theorem bareFromHistory_law : Measure.map bareFromHistory jointBareWarningLaw = wholeBareLaw :=
  jointBareWarningLaw_preserves_bare 0

instance : IsProbabilityMeasure jointBareWarningLaw := by
  unfold jointBareWarningLaw
  infer_instance

def halfFullKernel : Kernel WholeHalf MarkedPath :=
  condDistrib id bareFromHistory jointBareWarningLaw

instance : IsMarkovKernel halfFullKernel := by
  unfold halfFullKernel
  infer_instance

theorem halfFullKernel_exact :
    wholeBareLaw ⊗ₘ halfFullKernel =
      Measure.map (fun r : MarkedPath => (bareFromHistory r,r)) jointBareWarningLaw := by
  unfold halfFullKernel
  rw [← bareFromHistory_law]
  exact compProd_map_condDistrib bareFromHistory_measurable.aemeasurable measurable_id.aemeasurable

theorem halfFullKernel_owns_bare :
    ∀ᵐ p ∂wholeBareLaw,∀ᵐ r ∂halfFullKernel p,bareFromHistory r = p := by
  apply Measure.ae_ae_of_ae_compProd (μ := wholeBareLaw) (κ := halfFullKernel)
    (p := fun x : WholeHalf × MarkedPath => bareFromHistory x.2 = x.1)
  rw [halfFullKernel_exact]
  have hm : Measurable (fun r : MarkedPath => (bareFromHistory r,r)) :=
    bareFromHistory_measurable.prodMk measurable_id
  apply (ae_map_iff hm.aemeasurable (measurableSet_eq_fun
    (bareFromHistory_measurable.comp measurable_snd) measurable_fst)).mpr
  exact Eventually.of_forall (fun _ => rfl)

def rootWarning (r : MarkedPath) := warningRead r []

theorem rootWarning_measurable : Measurable rootWarning := warningRead_measurable []

theorem halfFullKernel_root :
    (halfFullKernel.map rootWarning) =ᵐ[wholeBareLaw] physicalWarningBitKernel := by
  have hc : condDistrib rootWarning bareFromHistory jointBareWarningLaw =ᵐ[wholeBareLaw]
      (halfFullKernel.map rootWarning) := by
    rw [← bareFromHistory_law]
    have hbare : AEMeasurable bareFromHistory jointBareWarningLaw :=
      bareFromHistory_measurable.aemeasurable
    have hid : AEMeasurable (id : MarkedPath → MarkedPath) jointBareWarningLaw :=
      measurable_id.aemeasurable
    simpa only [Function.comp_id, halfFullKernel] using
      condDistrib_comp hbare hid rootWarning_measurable
  have ht : condDistrib rootWarning bareFromHistory jointBareWarningLaw =ᵐ[wholeBareLaw]
      physicalWarningBitKernel := by
    rw [← bareFromHistory_law]
    apply condDistrib_ae_eq_of_measure_eq_compProd bareFromHistory_measurable.aemeasurable
      rootWarning_measurable.aemeasurable
    rw [bareFromHistory_law]
    exact rootBitWithBare_law
  exact hc.symm.trans ht

theorem halfFullKernel_root_mass :
    ∀ᵐ p ∂wholeBareLaw,halfFullKernel p (rootWarning ⁻¹' {true}) = ENNReal.ofReal (p 0).val := by
  filter_upwards [halfFullKernel_root,goodBare_ae] with p h hp
  rw [← Measure.map_apply rootWarning_measurable (measurableSet_singleton _),
    ← Kernel.map_apply _ rootWarning_measurable,h,physicalWarningBitKernel_true p hp]

#print axioms halfFullKernel_exact
#print axioms halfFullKernel_owns_bare
#print axioms halfFullKernel_root_mass
end Response.SATModel.EnergyBridge