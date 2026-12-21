module

public import SATEnergyIidLabelRead
@[expose] public section

/-!
# Lightweight product-measure regrouping for three true independent records

Separate banks of row labels and of tie/fallback bits can be regrouped
into three independent complete records, without an independence
hypothesis on any later selection.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Response.SATModel.EnergyBridge

section Product
variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
variable {μA : Measure A} {μB : Measure B} {μC : Measure C} {μD : Measure D}
  [SFinite μA] [SFinite μB] [SFinite μC] [SFinite μD]

omit [SFinite μA] [SFinite μB] [SFinite μC] [SFinite μD] in
theorem measurePreserving_pair [SFinite μA] [SFinite μC] {f : A → B} {g : C → D}
    (hf : MeasurePreserving f μA μB) (hg : MeasurePreserving g μC μD) :
    MeasurePreserving (Prod.map f g) (μA.prod μC) (μB.prod μD) :=
  ⟨hf.measurable.prodMap hg.measurable,by
    rw [← Measure.map_prod_map _ _ hf.measurable hg.measurable,hf.map_eq,hg.map_eq]⟩

theorem measurePreserving_exchange :
    MeasurePreserving (fun x : (A × B) × (C × D) => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
      ((μA.prod μB).prod (μC.prod μD)) ((μA.prod μC).prod (μB.prod μD)) := by
  have h1 := measurePreserving_prodAssoc μA μB (μC.prod μD)
  have h2 := measurePreserving_pair (MeasurePreserving.id μA)
    (MeasurePreserving.symm (MeasurableEquiv.prodAssoc : (B × C) × D ≃ᵐ B × C × D)
      (measurePreserving_prodAssoc μB μC μD))
  have h3 := measurePreserving_pair (MeasurePreserving.id μA) (measurePreserving_pair
    (Measure.measurePreserving_swap (μ := μB) (ν := μC)) (MeasurePreserving.id μD))
  have h4 := measurePreserving_pair (MeasurePreserving.id μA) (measurePreserving_prodAssoc μC μB μD)
  have h5 := MeasurePreserving.symm (MeasurableEquiv.prodAssoc : (A × C) × (B × D) ≃ᵐ A × C × (B × D))
    (measurePreserving_prodAssoc μA μC (μB.prod μD))
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

theorem measurePreserving_exchange3 :
    MeasurePreserving (fun x : (A × A × A) × (B × B × B) =>
        ((x.1.1,x.2.1),(x.1.2.1,x.2.2.1),(x.1.2.2,x.2.2.2)))
      ((μA.prod (μA.prod μA)).prod (μB.prod (μB.prod μB)))
      ((μA.prod μB).prod ((μA.prod μB).prod (μA.prod μB))) := by
  let h := @measurePreserving_exchange A (A × A) B (B × B) _ _ _ _
    μA (μA.prod μA) μB (μB.prod μB) _ _ _ _
  let g := measurePreserving_pair (MeasurePreserving.id (μA.prod μB))
    (@measurePreserving_exchange A A B B _ _ _ _ μA μA μB μB _ _ _ _)
  exact g.comp h
end Product

section Triple
variable {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]

theorem measurePreserving_piTriple :
    MeasurePreserving (fun x : Fin 3 → A => (x 0,x 1,x 2))
      (Measure.infinitePi (fun _ : Fin 3 => μ)) (μ.prod (μ.prod μ)) := by
  rw [Measure.infinitePi_eq_pi]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => A) 0
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin 3 => μ))
      (μ.prod (Measure.pi (fun _ : Fin 2 => μ))) := measurePreserving_piFinSuccAbove _ _
  have hg := measurePreserving_pair (MeasurePreserving.id μ) (measurePreserving_finTwoArrow μ)
  exact hg.comp he
end Triple

#print axioms measurePreserving_exchange3
#print axioms measurePreserving_piTriple
end Response.SATModel.EnergyBridge
