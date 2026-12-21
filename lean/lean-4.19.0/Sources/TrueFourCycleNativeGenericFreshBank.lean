module

public import TrueFourCycleNativeFreshEventAdmission
public import TrueFourCycleNativeLatePrivateProduct
@[expose] public section

/-! Named core marks and ordinary marks may occupy disjoint keys
in the same unread bank. Their coordinates can be pinned jointly
while retaining independent side cones of unequal sizes. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {I P J : Type*} {W : J→Type*} [Fintype I] [Fintype P] [Fintype J] [∀ j,Fintype (W j)]

def finiteDependentClockCurry (W : J→Type*) : ((Σ j,W j)→ℝ) ≃ᵐ (∀ j,W j→ℝ) where
  toEquiv := Equiv.piCurry (fun _ _=>ℝ)
  measurable_toFun := measurable_pi_lambda _ (fun j=>measurable_pi_lambda _ (fun w=>measurable_pi_apply (⟨j,w⟩ : Σ j,W j)))
  measurable_invFun := measurable_pi_lambda _ (fun p=>(measurable_pi_apply p.2).comp (measurable_pi_apply p.1))

theorem finite_dependent_clock_curry_preserves (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (finiteDependentClockCurry W) (PriorityClockLaw.clockMeasure μ)
      (Measure.pi (fun j : J => (PriorityClockLaw.clockMeasure μ : Measure (W j→ℝ)))) := by
  letI : ∀ j : J,SigmaFinite (PriorityClockLaw.clockMeasure μ : Measure (W j→ℝ)) :=
    fun _=>by unfold PriorityClockLaw.clockMeasure; infer_instance
  let e := finiteDependentClockCurry W
  apply MeasurePreserving.symm e.symm
  refine ⟨e.symm.measurable,?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hS)]
  have hEq : e.symm ⁻¹' (univ.pi S)=univ.pi (fun j : J=>univ.pi (fun w : W j=>S ⟨j,w⟩)) := by
    ext x
    simp only [mem_preimage,mem_univ_pi]
    exact ⟨fun h j w=>h ⟨j,w⟩,fun h p=>h p.1 p.2⟩
  rw [hEq]
  unfold PriorityClockLaw.clockMeasure
  rw [Measure.pi_pi (fun j : J=>Measure.pi (fun _ : W j=>μ)),Fintype.prod_sigma]
  simp only [Measure.pi_pi]

theorem exact_pinned_and_unequal_side_bank_product
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (key : P⊕(Σ j,W j)↪I) :
    MeasurePreserving (fun x : I→ℝ=>(fun p=>x (key (.inl p)),fun j w=>x (key (.inr ⟨j,w⟩))))
      (PriorityClockLaw.clockMeasure μ) ((PriorityClockLaw.clockMeasure μ : Measure (P→ℝ)).prod
        (Measure.pi (fun j : J=>(PriorityClockLaw.clockMeasure μ : Measure (W j→ℝ))))) := by
  letI : IsProbabilityMeasure (PriorityClockLaw.clockMeasure μ : Measure (P→ℝ)) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  letI : IsProbabilityMeasure (PriorityClockLaw.clockMeasure μ : Measure ((Σ j,W j)→ℝ)) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  have h₀ := clock_marginal_embedding μ key
  have h₁ := measurePreserving_sumPiEquivProdPi (fun _ : P⊕(Σ j,W j)=>μ)
  have h₂ := (MeasurePreserving.id (PriorityClockLaw.clockMeasure μ : Measure (P→ℝ))).prod
    (finite_dependent_clock_curry_preserves (W:=W) μ)
  exact h₂.comp (h₁.comp h₀)

theorem actual_unequal_bank_gate_sections
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (key : P⊕(Σ j,W j)↪I)
    (F : Set (P→ℝ)) (hF : MeasurableSet F)
    (C : ∀ j,(P→ℝ)→Set (W j→ℝ))
    (hC : ∀ j,MeasurableSet {q : (P→ℝ)×(W j→ℝ) | q.2∈C j q.1}) :
    PriorityClockLaw.clockMeasure μ
      {x : I→ℝ | (fun p=>x (key (.inl p)))∈F ∧
        ∀ j,(fun w=>x (key (.inr ⟨j,w⟩)))∈C j (fun p=>x (key (.inl p)))} =
    ∫⁻ t in F,∏ j,(PriorityClockLaw.clockMeasure μ : Measure (W j→ℝ)) (C j t)
      ∂(PriorityClockLaw.clockMeasure μ) := by
  classical
  letI : IsProbabilityMeasure (PriorityClockLaw.clockMeasure μ : Measure (P→ℝ)) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  letI : ∀ j : J,IsProbabilityMeasure (PriorityClockLaw.clockMeasure μ : Measure (W j→ℝ)) :=
    fun _=>by unfold PriorityClockLaw.clockMeasure; infer_instance
  let c := fun x : I→ℝ=>(fun p=>x (key (.inl p)),fun j w=>x (key (.inr ⟨j,w⟩)))
  let E := {q : (P→ℝ)×(∀ j,W j→ℝ) | q.1∈F ∧ ∀ j,q.2 j∈C j q.1}
  have hE : MeasurableSet E := by
    have hEq : E=Prod.fst⁻¹'F ∩ ⋂ j,
        (fun q : (P→ℝ)×(∀ j,W j→ℝ)=>(q.1,q.2 j))⁻¹'{q | q.2∈C j q.1} := by
      ext q
      simp [E]
    rw [hEq]
    exact (hF.preimage measurable_fst).inter (MeasurableSet.iInter (fun j=>
      (hC j).preimage (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))))
  have hP := exact_pinned_and_unequal_side_bank_product μ key
  change (PriorityClockLaw.clockMeasure μ) (c⁻¹'E)=_
  rw [hP.measure_preimage hE.nullMeasurableSet,Measure.prod_apply hE,←lintegral_indicator hF]
  apply lintegral_congr
  intro t
  by_cases h : t∈F
  · have hRect : Prod.mk t⁻¹'E=univ.pi (fun j=>C j t) := by
      ext z
      simp [E,h]
    rw [hRect,Measure.pi_pi,indicator_of_mem h]
  · have hEmpty : Prod.mk t⁻¹'E=∅ := by
      ext z
      simp [E,h]
    rw [hEmpty,measure_empty,indicator_of_not_mem h]

end
end JSP960.TrueFourCycle

