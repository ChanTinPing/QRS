module

public import SATReversePathComparison
public import SATReverseActualNativeSignedPalm
public import SATReverseVariableContinuation
@[expose] public section

/-! Total comparison on the actual signed alphabet. Complete only the
*forward* null cells, never the reverse labels: in particular a test
whether a hidden label is reachable is not used to sample. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set Filter MeasureTheory ProbabilityTheory InformationTheory Finset
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

abbrev DoubleFieldWindow (d : ℕ) := FieldWindow d × FieldWindow d

def variableForwardContinuation (d : ℕ) (s : Bool) (q : LiteralEdgeReport d)
    (τ : Measure (DoubleFieldWindow d)) :=
  if variableCavityRecordLaw (variableLabelCell d (edgeLastVariable d q))=0 then
    Measure.dirac (defaultWordPort (defaultSignedEdge d))
  else maskedVariableContinuation d s q τ

def clauseForwardContinuation (d : ℕ) (s : Bool) (q : LiteralEdgeReport d)
    (τ : Measure (FieldWindow d)) :=
  if clauseCavityRecordLaw (clauseLabelCell d (edgeLastClause d q))=0 then
    Measure.dirac (defaultWordPort (defaultSignedEdge d))
  else maskedClauseContinuation d s q τ

theorem variableForwardContinuation_probability (d : ℕ) (s : Bool) (q : LiteralEdgeReport d)
    (τ : Measure (DoubleFieldWindow d)) [IsFiniteMeasure τ] :
    IsProbabilityMeasure (variableForwardContinuation d s q τ) := by
  unfold variableForwardContinuation
  split
  · infer_instance
  rename_i ha
  let a := edgeLastVariable d q
  let ξ := variableFixedCavity d a
  let X := interiorized variableFieldVal
  let Q := completedTransition ξ X τ (pairCutRead d) q.2.2
  let _ : IsProbabilityMeasure ξ := cond_isProbabilityMeasure ha
  have hM : Measurable (cutRead d) := measurable_subtypeVal.comp (windowField_meas d)
  have hy : Measurable (pairCutRead d) := (hM.comp measurable_snd).mul (hM.comp measurable_fst)
  have hI : Integrable (fieldInverse ∘ X) ξ := by
    simpa only [pow_one,Function.comp_def,X,ξ,variableFixedCavity] using
      (reportCavity_integrable (r:=literalVariableLabel d) variableCavityRecordLaw (variableInterior_moment 1) a)
  let _ : IsProbabilityMeasure Q := completedTransition_probability ξ
    (interiorized_measurable variableFieldVal_measurable) hI τ hy (pairCutRead_mem d) q.2.2
  change IsProbabilityMeasure (variablePanelKernel d s (panelOfEdge d q) ∘ₘ Q)
  infer_instance

theorem clauseForwardContinuation_probability (d : ℕ) (s : Bool) (q : LiteralEdgeReport d)
    (τ : Measure (FieldWindow d)) [IsFiniteMeasure τ] :
    IsProbabilityMeasure (clauseForwardContinuation d s q τ) := by
  unfold clauseForwardContinuation
  split
  · infer_instance
  rename_i hb
  let b := edgeLastClause d q
  let ξ := clauseFixedCavity d b
  let X := interiorized clauseFieldVal
  let N := ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign s)
  let Q := completedTransition ξ X τ (cutRead d) q.2.1
  let _ : IsProbabilityMeasure ξ := cond_isProbabilityMeasure hb
  let _ : IsFiniteMeasure clausePortMarkIntensity := by
    unfold clausePortMarkIntensity clauseSignLaw
    infer_instance
  let _ : IsProbabilityMeasure N := cond_isProbabilityMeasure (clause_word_positive_mark_support s)
  have hy : Measurable (cutRead d) := measurable_subtypeVal.comp (windowField_meas d)
  have hY := fun u=>(windowField d u).property
  have hI : Integrable (fieldInverse ∘ X) ξ := by
    simpa only [pow_one,Function.comp_def,X,ξ,clauseFixedCavity] using
      (reportCavity_integrable (r:=literalClauseLabel d) clauseCavityRecordLaw (clauseInterior_moment 1) b)
  let _ : IsProbabilityMeasure Q := completedTransition_probability ξ
    (interiorized_measurable clauseFieldVal_measurable) hI τ hy hY q.2.1
  have hψ := clauseContinuationRead_measurable d (knownClauseParent d q)
  exact (Measure.isProbabilityMeasure_map_iff (μ:=Q.prod N) hψ.aemeasurable).2 inferInstance

#print axioms variableForwardContinuation_probability
#print axioms clauseForwardContinuation_probability
end Response.SATModel.ReverseReport
