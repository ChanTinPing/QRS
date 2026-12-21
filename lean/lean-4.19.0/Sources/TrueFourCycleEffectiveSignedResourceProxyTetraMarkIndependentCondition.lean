module

public import TrueFourCycleEffectiveSignedResourceProxyTetraConditionalProduct
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset
open scoped BigOperators Classical
noncomputable section

/-- Conditioning only seed coordinates neither seals nor reveals any
mark. Exact common-product posterior, not just the survival fractions. -/
theorem effective_life_box_leaves_marks_independent
    {X F : Type*} [MeasurableSpace X] [Fintype F] (M : Measure X)
    [IsProbabilityMeasure M] (μ : F→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (A : F→Set ℝ) (hA : ∀ i,μ i (A i)≠0) :
    let Ω := M.prod (Measure.pi μ)
    let E := (univ : Set X) ×ˢ (Set.univ.pi A)
    (Ω E)⁻¹ • Ω.restrict E =
      M.prod (Measure.pi (fun i=>(μ i (A i))⁻¹ • (μ i).restrict (A i))) := by
  intro Ω E
  have hE : Ω E=Measure.pi μ (Set.univ.pi A) := by
    simp [Ω,E,Measure.prod_prod]
  rw [hE,←effective_tetra_seed_product_condition μ A hA]
  have hRes : Ω.restrict E=M.prod ((Measure.pi μ).restrict (Set.univ.pi A)) := by
    unfold Ω E
    rw [←Measure.prod_restrict,Measure.restrict_univ]
  rw [hRes]
  have hP0 : Measure.pi μ (Set.univ.pi A) ≠ 0 := by
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr (fun i _=>hA i)
  haveI : IsProbabilityMeasure (((Measure.pi μ) (Set.univ.pi A))⁻¹ •
      (Measure.pi μ).restrict (Set.univ.pi A)) := by
    constructor
    simp only [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hP0 (measure_ne_top _ _)
  symm
  refine Measure.prod_eq (fun s t hs ht=>?_ )
  rw [Measure.smul_apply,smul_eq_mul,Measure.prod_prod,
    Measure.smul_apply,smul_eq_mul]
  ac_rfl

#print axioms effective_life_box_leaves_marks_independent
end
end JSP960.TrueFourCycle

