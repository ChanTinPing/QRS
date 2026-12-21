module

public import SATEnergyEdgeFullPublicBridge
public import SATEnergyActualChildDecodeProduct
public import SATEnergyThreeProductRegroup
@[expose] public section

/-! Each of the three literal ports of the actual selected clause has
the same unbiased rooted edge law. Bring the named variable first and
retain the **original order** of the other two ports. No load-dependent
choice of distinguished port is made. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

abbrev LiteralTriple (A : Type) := A×A×A

def literalFront {A : Type} (i : Fin 3) : LiteralTriple A→LiteralTriple A :=
  if i.val=0 then id else if i.val=1 then (fun z=>(z.2.1,z.1,z.2.2)) else (fun z=>(z.2.2,z.1,z.2.1))

theorem literalFront_measurable {A : Type} [MeasurableSpace A] (i : Fin 3) :
    Measurable (literalFront (A:=A) i) := by
  by_cases h : i.val=0
  · simpa [literalFront,h] using (measurable_id : Measurable (id : LiteralTriple A→LiteralTriple A))
  · by_cases h₁ : i.val=1
    · have he : literalFront (A:=A) i = (fun z => (z.2.1,z.1,z.2.2)) :=
        funext (fun z=>by simp only [literalFront,ite_eq_right h,ite_eq_left h₁])
      rw [he]
      exact (measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    · have he : literalFront (A:=A) i = (fun z => (z.2.2,z.1,z.2.1)) :=
        funext (fun z=>by simp only [literalFront,ite_eq_right h,ite_eq_right h₁])
      rw [he]
      exact (measurable_snd.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

theorem literalFront_product {A : Type} [MeasurableSpace A]
    (a b c : Measure A) [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] (i : Fin 3) :
    MeasurePreserving (literalFront i) (a.prod (b.prod c)) ((literalFront i (a,b,c)).1.prod
      ((literalFront i (a,b,c)).2.1.prod (literalFront i (a,b,c)).2.2)) := by
  by_cases h : i.val=0
  · simpa only [literalFront,ite_eq_left h,id_eq] using MeasurePreserving.id (a.prod (b.prod c))
  · by_cases h₁ : i.val=1
    · simp only [literalFront,ite_eq_right h,ite_eq_left h₁]
      have acc := MeasurePreserving.symm (MeasurableEquiv.prodAssoc :
        (A×A)×A ≃ᵐ A×A×A) (measurePreserving_prodAssoc a b c)
      exact (measurePreserving_prodAssoc b a c).comp
        ((measurePreserving_pair (Measure.measurePreserving_swap (μ:=a) (ν:=b))
          (MeasurePreserving.id c)).comp acc)
    · simp only [literalFront,ite_eq_right h,ite_eq_right h₁]
      exact (Measure.measurePreserving_swap (μ:=a.prod b) (ν:=c)).comp
        (MeasurePreserving.symm (MeasurableEquiv.prodAssoc :
        (A×A)×A ≃ᵐ A×A×A) (measurePreserving_prodAssoc a b c))

theorem literalFront_bare_preserving (i : Fin 3) :
    MeasurePreserving (literalFront i) clauseBareLaw clauseBareLaw := by
  have he : literalFront i (wholeBareLaw,wholeBareLaw,wholeBareLaw) =
      (wholeBareLaw,wholeBareLaw,wholeBareLaw) := by by_cases h : i.val=0 <;> by_cases h₁ : i.val=1 <;> simp [literalFront,h,h₁]
  simpa only [clauseBareLaw,he] using literalFront_product wholeBareLaw wholeBareLaw wholeBareLaw i

theorem literalFront_rawClause (i : Fin 3) (p : BareTriple) :
    Measure.map (literalFront i) (rawClauseKernel p)=rawClauseKernel (literalFront i p) := by
  simp only [rawClauseKernel,Kernel.parallelComp_apply]
  have h := (literalFront_product (halfFullKernel p.1) (halfFullKernel p.2.1) (halfFullKernel p.2.2) i).map_eq
  by_cases h₀ : i.val=0
  · simpa only [literalFront,ite_eq_left h₀,id_eq] using h
  · by_cases h₁ : i.val=1
    · simpa only [literalFront,ite_eq_right h₀,ite_eq_left h₁] using h
    · simpa only [literalFront,ite_eq_right h₀,ite_eq_right h₁] using h

theorem literalFront_legal_preimage (i : Fin 3) :
    literalFront i ⁻¹' allFalseMarksᶜ = allFalseMarksᶜ := by
  ext w
  change literalFront i w∈allFalseMarksᶜ ↔ w∈allFalseMarksᶜ
  unfold literalFront
  split
  · rfl
  · split
    · change (¬(rootWarning w.2.1=true ∧ rootWarning w.1=true ∧ rootWarning w.2.2=true)) ↔
        ¬(rootWarning w.1=true ∧ rootWarning w.2.1=true ∧ rootWarning w.2.2=true)
      tauto
    · change (¬(rootWarning w.2.2=true ∧ rootWarning w.1=true ∧ rootWarning w.2.1=true)) ↔
        ¬(rootWarning w.1=true ∧ rootWarning w.2.1=true ∧ rootWarning w.2.2=true)
      tauto

theorem literalFront_selected_ae (i : Fin 3) :
    ∀ᵐ p ∂clauseBareLaw,Measure.map (literalFront i) (clauseLegalMeasure p)=
      clauseLegalMeasure (literalFront i p) := by
  filter_upwards [clauseLegalMeasure_is_cond,
    (literalFront_bare_preserving i).quasiMeasurePreserving.ae clauseLegalMeasure_is_cond] with p h₀ h₁
  rw [h₀,h₁,← literalFront_rawClause i p,cond_map_to_report _ (literalFront_measurable i)
    allFalseMarks_measurable.compl,literalFront_legal_preimage]

theorem literalFront_rooted_preserving (i : Fin 3) :
    MeasurePreserving (Prod.map (literalFront i) (literalFront i)) rootedClauseWarningLaw rootedClauseWarningLaw := by
  let R : BareTriple→BareTriple := literalFront i
  let T : MarkedTriple→MarkedTriple := literalFront i
  have hR : Measurable R := literalFront_measurable i
  have hT : Measurable T := literalFront_measurable i
  let F := Prod.map R T
  refine ⟨hR.prodMap hT,?_⟩
  ext S hS
  have hF : Measurable F := hR.prodMap hT
  change Measure.map F (clauseBareLaw ⊗ₘ clauseLegalMeasure) S = (clauseBareLaw ⊗ₘ clauseLegalMeasure) S
  rw [Measure.map_apply hF hS,Measure.compProd_apply (hF hS),Measure.compProd_apply hS]
  let g := fun p : BareTriple=>clauseLegalMeasure p (Prod.mk p ⁻¹' S)
  have hg : Measurable g := clauseLegalMeasure.measurable_kernel_prodMk_left hS
  calc
    _ = ∫⁻ p,g (R p) ∂clauseBareLaw := by
      apply lintegral_congr_ae
      filter_upwards [literalFront_selected_ae i] with p hp
      change clauseLegalMeasure p (T ⁻¹' (Prod.mk (R p) ⁻¹' S))=g (R p)
      rw [← Measure.map_apply hT (hS.preimage measurable_prodMk_left)]
      exact congrArg (fun μ : Measure MarkedTriple => μ (Prod.mk (R p) ⁻¹' S)) hp
    _ = _ := (literalFront_bare_preserving i).lintegral_comp hg

#print axioms literalFront_selected_ae
#print axioms literalFront_rooted_preserving
end Response.SATModel.EnergyBridge
