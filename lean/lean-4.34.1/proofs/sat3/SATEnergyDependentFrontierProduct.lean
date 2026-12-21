module

public import SATEnergyFrontierProduct
@[expose] public section

/-! Dependent finite product reindexing of a common stationary frontier.
Its use is to group actual independent leaves by their parent slots. -/
noncomputable section
open scoped Classical
open MeasureTheory Set Finset
namespace Response.SATModel.EnergyBridge

theorem piSigma_uncurry_measures_preserving {I : Type} {J : I → Type}
    [Fintype I] [∀ i,Fintype (J i)] {X : Type} [MeasurableSpace X]
    (μ : ∀ i : I, J i → Measure X) [∀ i j,IsProbabilityMeasure (μ i j)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : I) (_ : J i) => X)).symm
      (Measure.pi (fun i : I => Measure.pi (μ i)))
      (Measure.pi (fun j : (Σ i : I,J i) => μ j.1 j.2)) := by
  let e := MeasurableEquiv.piCurry (fun (i : I) (_ : J i) => X)
  refine ⟨e.symm.measurable,(Measure.pi_eq (fun s hs => ?_)).symm⟩
  change (Measure.map e.symm (Measure.pi (fun i : I => Measure.pi (μ i))))
      (Set.univ.pi s)=_
  rw [Measure.map_apply e.symm.measurable (.univ_pi hs)]
  have hpre : e.symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : I => Set.univ.pi (fun j : J i => s ⟨i,j⟩)) := by
    ext a
    simp only [Set.mem_preimage,Set.mem_univ_pi]
    constructor
    · exact fun h i j => h ⟨i,j⟩
    · exact fun h j => h j.1 j.2
  rw [hpre,Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  simpa only [Finset.univ_sigma_univ] using
    (Finset.prod_sigma Finset.univ (fun _ => Finset.univ) (fun j => μ j.1 j.2 (s j))).symm

theorem piSigma_curry_measures_preserving {I : Type} {J : I → Type}
    [Fintype I] [∀ i,Fintype (J i)] {X : Type} [MeasurableSpace X]
    (μ : ∀ i : I, J i → Measure X) [∀ i j,IsProbabilityMeasure (μ i j)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : I) (_ : J i) => X))
      (Measure.pi (fun j : (Σ i : I,J i) => μ j.1 j.2))
      (Measure.pi (fun i : I => Measure.pi (μ i))) :=
  (piSigma_uncurry_measures_preserving (I:=I) (J:=J) μ).symm

#print axioms piSigma_curry_measures_preserving
end Response.SATModel.EnergyBridge
