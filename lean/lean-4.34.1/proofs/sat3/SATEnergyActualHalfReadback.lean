module

public import SATEnergyActualHalfKernel
public import SATEnergyActualWarningTrajectory
@[expose] public section

/-!
# The full conditional half kernel has all actual finite component reads

Every finite physical word law is the marginal of the same full half
kernel, simultaneously at almost all bare halves. These checks also
hold for every actual child occurrence of the random Poisson star.
-/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

def finiteWarningRead (d : ℕ) (r : MarkedPath) : TrueAddressCode := (r d).2

theorem finiteWarningRead_measurable (d : ℕ) : Measurable (finiteWarningRead d) :=
  measurable_snd.comp (measurable_pi_apply d)

theorem jointBare_with_finiteWarning (d : ℕ) :
    Measure.map (fun r => (bareFromHistory r,finiteWarningRead d r)) jointBareWarningLaw =
      wholeBareLaw ⊗ₘ actualTapeSpec.conditionalTape d := by
  rw [← jointBareWarningLaw_window d]
  apply Measure.map_congr
  filter_upwards [jointBareWarningLaw_coherent] with r hr
  exact Prod.ext (hr d).1.symm rfl

theorem halfFullKernel_finite_warning (d : ℕ) :
    (halfFullKernel.map (finiteWarningRead d)) =ᵐ[wholeBareLaw] actualTapeSpec.conditionalTape d := by
  have hc : condDistrib (finiteWarningRead d) bareFromHistory jointBareWarningLaw =ᵐ[wholeBareLaw]
      (halfFullKernel.map (finiteWarningRead d)) := by
    rw [← bareFromHistory_law]
    have hbare : AEMeasurable bareFromHistory jointBareWarningLaw :=
      bareFromHistory_measurable.aemeasurable
    have hid : AEMeasurable (id : MarkedPath → MarkedPath) jointBareWarningLaw :=
      measurable_id.aemeasurable
    simpa only [Function.comp_id, halfFullKernel] using
      condDistrib_comp hbare hid (finiteWarningRead_measurable d)
  have ht : condDistrib (finiteWarningRead d) bareFromHistory jointBareWarningLaw =ᵐ[wholeBareLaw]
      actualTapeSpec.conditionalTape d := by
    rw [← bareFromHistory_law]
    apply condDistrib_ae_eq_of_measure_eq_compProd bareFromHistory_measurable.aemeasurable
      (finiteWarningRead_measurable d).aemeasurable
    rw [bareFromHistory_law]
    exact jointBare_with_finiteWarning d
  exact hc.symm.trans ht

def halfKernelVerified (p : WholeHalf) : Prop :=
  goodBare p ∧ ∀ d S, (halfFullKernel.map (finiteWarningRead d)) p {S} = implementedWordWeight d p S

theorem halfKernelVerified_measurable : MeasurableSet {p | halfKernelVerified p} := by
  change MeasurableSet ({p : WholeHalf | goodBare p} ∩ {p : WholeHalf |
    ∀ d S, (halfFullKernel.map (finiteWarningRead d)) p {S} = implementedWordWeight d p S})
  refine goodBare_measurable.inter ?_
  apply Measurable.setOf
  apply Measurable.forall
  intro d
  apply Measurable.forall
  intro S
  exact ((halfFullKernel.map (finiteWarningRead d)).measurable_coe (measurableSet_singleton S)).eq
    (implementedWordWeight_measurable d S)

theorem halfKernelVerified_ae : ∀ᵐ p ∂wholeBareLaw,halfKernelVerified p := by
  have h : ∀ᵐ p ∂wholeBareLaw,∀ d,
      (halfFullKernel.map (finiteWarningRead d)) p = actualTapeSpec.conditionalTape d p :=
    ae_all_iff.mpr halfFullKernel_finite_warning
  filter_upwards [goodBare_ae,h] with p hp hm
  exact ⟨hp,fun d S => (congrArg (fun μ : Measure TrueAddressCode => μ {S}) (hm d)).trans
    (actualTapeSpec.conditionalTape_atom d p S)⟩

theorem halfKernelVerified_is_exact {p : WholeHalf} (h : halfKernelVerified p) (d : ℕ) :
    (halfFullKernel.map (finiteWarningRead d)) p = exactEncodedLaw d p := by
  apply Measure.ext_of_singleton
  intro S
  rw [h.2 d S,exactEncodedLaw_atom d p S h.1]
  simp [implementedWordWeight,h.1]

theorem physicalChildren_have_same_kernel_reads :
    ∀ᵐ p ∂wholeStarLaw,
      (∀ i : Fin p.1.1,halfKernelVerified (p.1.2 i).1 ∧ halfKernelVerified (p.1.2 i).2) ∧
      (∀ i : Fin p.2.1,halfKernelVerified (p.2.2 i).1 ∧ halfKernelVerified (p.2.2 i).2) :=
  wholeStar_ae_each_child halfKernelVerified_measurable halfKernelVerified_ae

#print axioms halfFullKernel_finite_warning
#print axioms halfKernelVerified_is_exact
#print axioms physicalChildren_have_same_kernel_reads
end Response.SATModel.EnergyBridge