module

public import SATEnergyPhysicalArmPrior
public import Response.SAT.Poisson
@[expose] public section

/-!
# A real Poisson list retaining the count commutes with coordinatewise reads

The degree is retained as part of the observation, not mixed away.
This gives an exact variable-length product law for lists of refined
bare branch records. It is used to prove finite-depth field consistency.
-/
noncomputable section
open scoped Classical ENNReal
namespace Response.SATModel.EnergyBridge
open MeasureTheory Response.ER

theorem measurable_sigma_mk_of {I : Type*} {X : I → Type*} [∀ i,MeasurableSpace (X i)]
    (i : I) : Measurable (Sigma.mk i : X i → Sigma X) := by
  apply Measurable.of_le_map
  exact iInf_le _ i

theorem measurable_of_sigma_components {I : Type*} {X : I → Type*} [∀ i,MeasurableSpace (X i)]
    {Y : Type*} [MeasurableSpace Y] {f : Sigma X → Y}
    (h : ∀ i, Measurable (fun x : X i => f ⟨i,x⟩)) : Measurable f := by
  apply Measurable.of_comap_le
  change _ ≤ ⨅ i, (inferInstance : MeasurableSpace (X i)).map (Sigma.mk i)
  apply le_iInf
  intro i
  rw [← MeasurableSpace.comap_le_iff_le_map,MeasurableSpace.comap_comp]
  exact (h i).comap_le

abbrev CountedReport (X : Type) := Σ k : ℕ, Fin k → X

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def arityLayer (μ : ProbabilityMeasure X) (k : ℕ) : ProbabilityMeasure (CountedReport X) :=
  ProbabilityMeasure.map (⟨piReport μ.toMeasure k, inferInstance⟩ : ProbabilityMeasure (Fin k → X))
    (Sigma.mk (β := fun n : ℕ => Fin n → X) k)

def countedPoisson (d : ℝ) (μ : ProbabilityMeasure X) : ProbabilityMeasure (CountedReport X) :=
  Response.SAT.poissonMix d (arityLayer μ)

def rawRead (f : X → Y) (p : CountedReport X) : CountedReport Y := ⟨p.1,fun i => f (p.2 i)⟩

theorem rawRead_meas {f : X → Y} (hf : Measurable f) : Measurable (rawRead f) := by
  apply measurable_of_sigma_components
  intro k
  exact (measurable_sigma_mk_of k).comp (Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i)))

theorem arityLayer_map (μ : ProbabilityMeasure X) (k : ℕ) {f : X → Y} (hf : Measurable f) :
    Measure.map (rawRead f) (arityLayer μ k).toMeasure = (arityLayer (ProbabilityMeasure.map μ f) k).toMeasure := by
  change Measure.map (rawRead f) (Measure.map (Sigma.mk k) (piReport μ.toMeasure k)) =
    Measure.map (Sigma.mk k) (piReport (Measure.map f μ.toMeasure) k)
  rw [Measure.map_map (rawRead_meas hf) (measurable_sigma_mk_of k)]
  let h := fun a : Fin k → X => fun i => f (a i)
  have hhm : Measurable h := Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i))
  change Measure.map ((Sigma.mk (β := fun n : ℕ => Fin n → Y) k) ∘ h) (piReport μ.toMeasure k) = _
  rw [← Measure.map_map (measurable_sigma_mk_of k) hhm]
  congr 1
  exact Measure.pi_map_pi (fun _ => hf.aemeasurable)

theorem countedPoisson_map (d : ℝ) (μ : ProbabilityMeasure X) {f : X → Y} (hf : Measurable f) :
    Measure.map (rawRead f) (countedPoisson d μ).toMeasure =
      (countedPoisson d (ProbabilityMeasure.map μ f)).toMeasure := by
  change Measure.map (rawRead f) (Measure.sum (fun k =>
      ENNReal.ofReal (poissonMass (max d 0) k) • (arityLayer μ k).toMeasure)) =
    Measure.sum (fun k => ENNReal.ofReal (poissonMass (max d 0) k) • (arityLayer (ProbabilityMeasure.map μ f) k).toMeasure)
  rw [Measure.map_sum (rawRead_meas hf).aemeasurable]
  congr 1
  funext k
  rw [Measure.map_smul _ (rawRead_meas hf).aemeasurable,arityLayer_map μ k hf]

#print axioms measurable_of_sigma_components
#print axioms arityLayer_map
#print axioms countedPoisson_map
end Response.SATModel.EnergyBridge
