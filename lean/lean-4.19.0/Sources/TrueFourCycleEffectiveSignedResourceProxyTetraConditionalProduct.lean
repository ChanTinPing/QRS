module

public import TrueFourCycleEffectiveSignedResourceProxyTetraConditionalLife
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset
open scoped BigOperators Classical
noncomputable section

/-- Restricting the seal of each queried seed leaves the entire product
a product, including the exterior coordinates with seal set univ.
This is a finite measure equality, not merely matching its marginals. -/
theorem effective_tetra_seed_product_condition {F : Type*} [Fintype F]
    (μ : F→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (A : F→Set ℝ) (hA : ∀ i,μ i (A i)≠0) :
    ((Measure.pi μ) (Set.univ.pi A))⁻¹ • (Measure.pi μ).restrict (Set.univ.pi A) =
      Measure.pi (fun i=>(μ i (A i))⁻¹ • (μ i).restrict (A i)) := by
  classical
  let κ := fun i=>(μ i (A i))⁻¹ • (μ i).restrict (A i)
  haveI hκ (i : F) : IsProbabilityMeasure (κ i) := by
    constructor
    simp only [κ,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (hA i) (measure_ne_top _ _)
  symm
  change Measure.pi κ = _
  refine Measure.pi_eq (μ:=κ) (fun X hX=>?_ )
  rw [Measure.pi_pi, Measure.restrict_pi_pi,Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [κ,Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  rw [ENNReal.prod_inv_distrib (fun i _ j _ _=>Or.inl (hA i))]

#print axioms effective_tetra_seed_product_condition
end
end JSP960.TrueFourCycle

