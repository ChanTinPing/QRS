module

public import TrueFourCycleEffectiveDisjointPortLaw
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

def effectiveSigmaBlockSplit {I : Type*} (J : I→Type*) :
    ((Sigma J)→ℝ) ≃ᵐ (∀ i,J i→ℝ) where
  toFun x i j := x ⟨i,j⟩
  invFun x v := x v.1 v.2
  left_inv x := by funext v; cases v; rfl
  right_inv x := by funext i j; rfl
  measurable_toFun := measurable_pi_lambda _ (fun i=>measurable_pi_lambda _ (fun j=>by exact (measurable_pi_apply (⟨i,j⟩ : Sigma J) : Measurable (fun x : (Sigma J→ℝ)=>x ⟨i,j⟩))))
  measurable_invFun := measurable_pi_lambda _ (fun v=>(measurable_pi_apply v.2).comp (measurable_pi_apply v.1))

/-- A product of independent physical names factors exactly into
independent full blocks; arbitrary measurable port evaluators then give
the correct life laws by the preceding map theorem. -/
theorem effective_sigma_block_split_preserves {I : Type*} [Fintype I]
    (J : I→Type*) [∀ i,Fintype (J i)]
    (μ : Sigma J→Measure ℝ) [∀ z,IsProbabilityMeasure (μ z)] :
    MeasurePreserving (effectiveSigmaBlockSplit J) (Measure.pi μ)
      (Measure.pi (fun i=>Measure.pi (fun j=>μ ⟨i,j⟩))) := by
  classical
  let e := effectiveSigmaBlockSplit J
  have H : MeasurePreserving e.symm (Measure.pi (fun i=>Measure.pi (fun j=>μ ⟨i,j⟩))) (Measure.pi μ) := by
    refine ⟨e.symm.measurable,?_⟩
    symm
    refine Measure.pi_eq ?_
    intro s hs
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi countable_univ (fun i _=>hs i))]
    have hPre : e.symm ⁻¹' Set.univ.pi s=Set.univ.pi (fun i=>Set.univ.pi (fun j=>s ⟨i,j⟩)) := by
      ext x
      have hApply (z : Sigma J) : e.symm x z=x z.1 z.2 := rfl
      simp only [Set.mem_preimage,Set.mem_univ_pi,hApply]
      constructor
      · exact fun h i j=>h ⟨i,j⟩
      · exact fun h z=>h z.1 z.2
    rw [hPre,Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma' _).symm
  simpa only [MeasurableEquiv.symm_symm] using MeasurePreserving.symm e.symm H

#print axioms effective_sigma_block_split_preserves
end
end JSP960.TrueFourCycle
