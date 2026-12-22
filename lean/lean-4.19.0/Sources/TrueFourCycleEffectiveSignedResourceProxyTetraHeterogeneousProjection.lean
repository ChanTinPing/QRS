module

public import TrueFourCycleEffectiveSignedResourceProxyTetraConditionalProduct
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset
open scoped Classical BigOperators
noncomputable section

/-- Genuine product marginal for any selected *distinct* coordinates,
with coordinate-dependent lifetime priors and conditional measures. -/
theorem effective_heterogeneous_product_projection
    {I J : Type*} [Fintype I] [Fintype J] (e : J↪I)
    (μ : I→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun x : I→ℝ=> x ∘ e) (Measure.pi μ)
      (Measure.pi fun j=>μ (e j)) := by
  classical
  have hM : Measurable (fun x : I→ℝ=>x ∘ e) :=
    Measurable.of_eval (fun j=>measurable_pi_apply (e j))
  refine ⟨hM,?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  let U (i : I) := if h : ∃ j,e j=i then S (Classical.choose h) else univ
  have hU (j : J) : U (e j)=S j := by
    have hx : ∃ k,e k=e j := ⟨j,rfl⟩
    unfold U
    rw [dite_eq_left hx,e.injective (Classical.choose_spec hx)]
  have hPre : (fun x : I→ℝ=>x ∘ e) ⁻¹' (Set.univ.pi S)=Set.univ.pi U := by
    ext x
    simp only [Set.mem_preimage,mem_univ_pi,Function.comp_apply]
    constructor
    · intro H i
      unfold U
      split
      · rename_i hi
        simpa only [Classical.choose_spec hi] using H (Classical.choose hi)
      · trivial
    · intro H j
      simpa only [hU j] using H (e j)
  rw [Measure.map_apply hM (MeasurableSet.univ_pi hS),hPre,Measure.pi_pi]
  rw [←Finset.prod_subset (Finset.subset_univ (Finset.univ.map e)),Finset.prod_map]
  · exact Finset.prod_congr rfl (fun j _=>by rw [hU])
  · intro i _ hi
    have h : ¬∃ j,e j=i := by
      rintro ⟨j,rfl⟩
      exact hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    simp [U,h]

#print axioms effective_heterogeneous_product_projection
end
end JSP960.TrueFourCycle

