module

public import SATEnergyMeasuredResampling
@[expose] public section

/-! Replacing a coordinate by another independent draw preserves the
complete measured product on a finite literal leaf set. -/
noncomputable section
open scoped Classical
open MeasureTheory Set Finset
namespace Response.SATModel.EnergyBridge

theorem physicalProd_refresh_preserving {I X : Type} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (i : I) :
    MeasurePreserving (fun p : (I→X)×X => Function.update p.1 i p.2)
      ((Measure.pi (fun _ : I => μ)).prod μ) (Measure.pi (fun _ : I => μ)) := by
  have hm : Measurable (fun p : (I→X)×X => Function.update p.1 i p.2) := measurable_update'
  refine ⟨hm,(Measure.pi_eq (fun t ht => ?_)).symm⟩
  rw [Measure.map_apply hm (.univ_pi ht)]
  let r : I→Set X := Function.update t i Set.univ
  have he : (fun p : (I→X)×X => Function.update p.1 i p.2) ⁻¹' Set.univ.pi t =
      Set.univ.pi r ×ˢ t i := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_,?_⟩
      · by_cases hj : j=i
        · subst j
          simp [r]
        · change x.1 j∈Function.update t i univ j
          rw [Function.update_of_ne hj]
          simpa only [Function.update_of_ne hj] using h j
      · simpa only [Function.update_self] using h i
    · rintro ⟨h₁,h₂⟩ j
      by_cases hj : j=i
      · subst j
        simpa only [Function.update_self] using h₂
      · rw [Function.update_of_ne hj]
        simpa only [r,Function.update_of_ne hj] using h₁ j
  rw [he,Measure.prod_prod,Measure.pi_pi]
  rw [← Finset.prod_erase_mul _ (fun j : I => μ (r j)) (a:=i) (by simp),
    ← Finset.prod_erase_mul _ (fun j : I => μ (t j)) (a:=i) (by simp)]
  have h₀ : μ (r i) = 1 := by simp [r]
  rw [h₀,mul_one]
  congr 1
  exact Finset.prod_congr rfl (fun j hj => by simp [r,Function.update_of_ne (Finset.ne_of_mem_erase hj)])

#print axioms physicalProd_refresh_preserving
end Response.SATModel.EnergyBridge
