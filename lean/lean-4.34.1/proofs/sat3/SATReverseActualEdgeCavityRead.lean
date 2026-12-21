module

public import SATReverseActualReciprocal
@[expose] public section

/-! Exact distinguished-edge transition with the two independent
pre-compatibility cavity halves kept in the product. The normalized
one-sided transition is formed by conditioning the *actual*
selected law on the two chosen public fibres. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

section Split
variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]

def bipartiteSplit (w : (A×B)×(C×D)) : (A×C)×(B×D) :=
  ((w.1.1,w.2.1),(w.1.2,w.2.2))

theorem bipartiteSplit_measurable : Measurable (bipartiteSplit : (A×B)×(C×D)→_) :=
  ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

theorem split_compProd_parallel (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel A C) (η : Kernel B D) [IsMarkovKernel κ] [IsMarkovKernel η] :
    Measure.map bipartiteSplit ((μ.prod ν) ⊗ₘ (κ ∥ₖ η)) = (μ ⊗ₘ κ).prod (ν ⊗ₘ η) := by
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply bipartiteSplit_measurable (hs.prod ht),
    Measure.compProd_apply ((hs.prod ht).preimage bipartiteSplit_measurable),
    Measure.compProd_apply hs,Measure.compProd_apply ht]
  let fs := fun a : A => κ a ((fun c => (a,c)) ⁻¹' s)
  let ft := fun b : B => η b ((fun d => (b,d)) ⁻¹' t)
  have hsM : Measurable fs := Kernel.measurable_kernel_prodMk_left hs
  have htM : Measurable ft := Kernel.measurable_kernel_prodMk_left ht
  rw [← lintegral_prod_mul hsM.aemeasurable htM.aemeasurable]
  apply lintegral_congr
  intro p
  have he : (fun m => (p,m)) ⁻¹' (bipartiteSplit ⁻¹' (s ×ˢ t)) =
      ((fun c => (p.1,c)) ⁻¹' s) ×ˢ ((fun d => (p.2,d)) ⁻¹' t) := rfl
  rw [he,Kernel.parallelComp_apply,Measure.prod_prod]

end Split

abbrev VariableRecord := WholeHalf×MarkedPath
abbrev ClauseRecord := (WholeHalf×WholeHalf)×(MarkedPath×MarkedPath)

def variableCavityRecordLaw : Measure VariableRecord := wholeBareLaw ⊗ₘ halfFullKernel

instance : IsProbabilityMeasure variableCavityRecordLaw := by
  unfold variableCavityRecordLaw
  infer_instance

def clauseCavityRecordLaw : Measure ClauseRecord :=
  (wholeBareLaw.prod wholeBareLaw) ⊗ₘ (halfFullKernel ∥ₖ halfFullKernel)

instance : IsProbabilityMeasure clauseCavityRecordLaw := by
  unfold clauseCavityRecordLaw
  infer_instance

def joinActualEdge (p : VariableRecord×ClauseRecord) : LiteralEdgeWorld :=
  ((p.1.1,p.2.1),(p.1.2,p.2.2))

theorem joinActualEdge_measurable : Measurable joinActualEdge := by
  unfold joinActualEdge
  fun_prop

theorem split_rawActualEdge :
    Measure.map (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord) rawLiteralEdge =
      variableCavityRecordLaw.prod clauseCavityRecordLaw := by
  exact split_compProd_parallel _ _ _ _

def edgeReadWeight (p : VariableRecord×ClauseRecord) : ℝ≥0∞ :=
  edgeReciprocal (joinActualEdge p)

theorem edgeReadWeight_measurable : Measurable edgeReadWeight :=
  edgeReciprocal_measurable.comp joinActualEdge_measurable

theorem split_rootedActualEdge :
    Measure.map (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord) rootedClauseWarningLaw =
      (variableCavityRecordLaw.prod clauseCavityRecordLaw).withDensity edgeReadWeight := by
  rw [rootedClauseWarningLaw_reciprocal,← split_rawActualEdge]
  ext s hs
  rw [Measure.map_apply bipartiteSplit_measurable hs,
    withDensity_apply _ (hs.preimage bipartiteSplit_measurable),withDensity_apply _ hs,
    setLIntegral_map hs edgeReadWeight_measurable bipartiteSplit_measurable]
  rfl

theorem actual_one_sided_edge_read {s : Set VariableRecord} {t : Set ClauseRecord}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    let V := (variableCavityRecordLaw.restrict s).withDensity
      (fun a=>∫⁻ b in t,edgeReadWeight (a,b) ∂clauseCavityRecordLaw)
    Measure.map Prod.fst (ProbabilityTheory.cond
      (Measure.map (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord) rootedClauseWarningLaw)
      (s ×ˢ t))=(V Set.univ)⁻¹ • V := by
  rw [split_rootedActualEdge]
  exact conditional_paid_product_left variableCavityRecordLaw clauseCavityRecordLaw edgeReadWeight_measurable hs ht

#print axioms split_compProd_parallel
#print axioms split_rootedActualEdge
#print axioms actual_one_sided_edge_read
end Response.SATModel.ReverseReport

