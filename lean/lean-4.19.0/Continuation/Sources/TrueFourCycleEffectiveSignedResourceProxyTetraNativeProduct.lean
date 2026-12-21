module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeWinner
public import TrueFourCycleEffectiveSignedResourceProxyTetraHeterogeneousProjection
public import TrueFourCycleEffectiveSignedResourceProxyTetraTupleProduct
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory
open scoped Classical
noncomputable section

def effectiveTetraOtherPorts : Fin 2 ⊕ Fin 3 ↪ TetraPortKey :=
  ⟨Sum.elim (fun i=>![Sum.inr 1, Sum.inr 2] i) (fun i=>![Sum.inl 1,Sum.inl 2,Sum.inr 0] i),by decide⟩

theorem effective_tetra_forget_own_seed_preserving (μ : TetraPortKey→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] :
    MeasurePreserving effectiveTetraForgetOwnSeed (Measure.pi μ)
      (((μ (.inr 1)).prod (μ (.inr 2))).prod ((μ (.inl 1)).prod ((μ (.inl 2)).prod (μ (.inr 0))))) := by
  let e := effectiveTetraOtherPorts
  let ν := fun i=>μ (e i)
  have hP := effective_heterogeneous_product_projection e μ
  have hS := measurePreserving_sumPiEquivProdPi (X:=fun _ : Fin 2⊕Fin 3=>ℝ) ν
  have hF := (effective_fin_two_tuple_product (fun i=>ν (.inl i))).prod
    (effective_fin_three_tuple_product (fun i=>ν (.inr i)))
  exact hF.comp (hS.comp hP)

#print axioms effective_tetra_forget_own_seed_preserving
end
end JSP960.TrueFourCycle

