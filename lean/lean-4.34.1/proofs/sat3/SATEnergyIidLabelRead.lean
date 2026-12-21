module

public import SATEnergyLiveLabelLocality
public import Mathlib.Probability.ProductMeasure
@[expose] public section

/-!
# Fresh labels can be allocated by a measurable injective address read

Injective reads of the independently sampled countable coordinate
array remain independent. No labels from either marked subtree are used
by the actual off-path clock. This is an equality of experiment laws,
not a claim of independent forwarding after the true conditioning.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

section Iid
variable {I J X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem iid_read_injective (f : I → J) (hf : Function.Injective f) :
    (Measure.infinitePi (fun _ : J => μ)).map (fun x : J → X => fun i : I => x (f i)) =
      Measure.infinitePi (fun _ : I => μ) := by
  let e : I ≃ Set.range f := Equiv.ofInjective f hf
  let h : ((j : Set.range f) → X) ≃ᵐ (I → X) :=
    MeasurableEquiv.piCongrLeft (fun _ : I => X) e.symm
  have he : (fun x : J → X => fun i : I => x (f i)) = h ∘ (Set.range f).domRestrict := by
    funext x i
    simp only [Function.comp_apply]
    rw [← e.symm.apply_symm_apply i] 
    simp only [h,MeasurableEquiv.piCongrLeft_apply_apply,Set.domRestrict_apply]
    rw [e.symm.apply_symm_apply]
    rfl
  rw [he,← Measure.map_map h.measurable (by fun_prop),Measure.infinitePi_map_restrict']
  exact Measure.infinitePi_map_piCongrLeft (fun _ : I => μ) e.symm

theorem iid_read_from_independent_arrays (f : I → Fin 3 × J) (hf : Function.Injective f) :
    (Measure.infinitePi (fun _ : Fin 3 => Measure.infinitePi (fun _ : J => μ))).map
      (fun x : Fin 3 → J → X => fun i : I => x (f i).1 (f i).2) =
      Measure.infinitePi (fun _ : I => μ) := by
  let g := fun y : Fin 3 × J → X => fun i : I => y (f i)
  let h := (MeasurableEquiv.curry (Fin 3) J X).symm
  have he : (fun x : Fin 3 → J → X => fun i : I => x (f i).1 (f i).2) = g ∘ h := rfl
  have hg : Measurable g := Measurable.of_eval (fun i => measurable_pi_apply (f i))
  rw [he,← Measure.map_map hg h.measurable]
  rw [show (Measure.infinitePi (fun _ : Fin 3 => Measure.infinitePi (fun _ : J => μ))).map h =
    Measure.infinitePi (fun _ : Fin 3 × J => μ) from Measure.infinitePi_map_curry_symm (fun _ _ => μ)]
  exact iid_read_injective μ f hf
end Iid

end Response.SATModel.EnergyBridge
