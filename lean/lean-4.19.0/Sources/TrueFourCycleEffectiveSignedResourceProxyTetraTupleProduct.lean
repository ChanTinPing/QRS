module

public import TrueFourCycleEffectiveSignedResourceProxyTetraConditionalProduct
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory
noncomputable section

theorem effective_fin_two_tuple_product (μ : Fin 2→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun x : Fin 2→ℝ=>(x 0,x 1)) (Measure.pi μ) ((μ 0).prod (μ 1)) := by
  have h := measurePreserving_piFinSuccAbove (α:=fun _=>ℝ) μ (0:Fin 2)
  have H := (MeasurePreserving.id (μ 0)).prod
    (measurePreserving_piUnique (X:=fun _ : Fin 1=>ℝ) (fun j=>μ ((0:Fin 2).succAbove j)))
  exact H.comp h

theorem effective_fin_three_tuple_product (μ : Fin 3→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun x : Fin 3→ℝ=>(x 0,x 1,x 2)) (Measure.pi μ)
      ((μ 0).prod ((μ 1).prod (μ 2))) := by
  have h := measurePreserving_piFinSuccAbove (α:=fun _=>ℝ) μ (0:Fin 3)
  have H := (MeasurePreserving.id (μ 0)).prod
    (effective_fin_two_tuple_product (fun j=>μ ((0:Fin 3).succAbove j)))
  exact H.comp h

#print axioms effective_fin_three_tuple_product
end
end JSP960.TrueFourCycle

