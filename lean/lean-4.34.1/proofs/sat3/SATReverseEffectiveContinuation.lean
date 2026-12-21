module

public import SATReverseLiveWordReply
public import SATReverseHistoryVanish
@[expose] public section

/-! Replace one real marked-word step by the forward cavity without
its compatibility tilt. All *copies* of the entering bare labels and
bit are retained by the deterministic word construction. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

variable {d : ℕ}

def effectiveDraw (s : Bool) (a : SignedLiteralEdgeReport d) : Measure (SignalPort d) :=
  let x := edgeLastVariable d a.2
  let y := edgeLastClause d a.2
  if s then
    if clauseCavityRecordLaw (clauseLabelCell d y)=0 then Measure.dirac (defaultWordPort a)
    else ((clauseFixedCavity d y).prod
      (ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign a.1))).map
      (clauseContinuationRead d (knownClauseParent d a.2))
  else
    if variableCavityRecordLaw (variableLabelCell d x)=0 then Measure.dirac (defaultWordPort a)
    else variablePanelKernel d a.1 (panelOfEdge d a.2) ∘ₘ variableFixedCavity d x

instance effective_prob (s : Bool) (a : SignedLiteralEdgeReport d) :
    IsProbabilityMeasure (effectiveDraw s a) := by
  let x := edgeLastVariable d a.2
  let y := edgeLastClause d a.2
  cases s
  · unfold effectiveDraw
    simp only [Bool.false_eq_true,↓reduceIte]
    split
    · infer_instance
    · rename_i hx
      let _ : IsProbabilityMeasure (variableFixedCavity d x) := cond_isProbabilityMeasure hx
      infer_instance
  · unfold effectiveDraw
    simp only [↓reduceIte]
    split
    · infer_instance
    · rename_i hy
      let N := ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign a.1)
      let _ : IsProbabilityMeasure (clauseFixedCavity d y) := cond_isProbabilityMeasure hy
      let _ : IsFiniteMeasure clausePortMarkIntensity := by
        unfold clausePortMarkIntensity clauseSignLaw
        infer_instance
      let _ : IsProbabilityMeasure N := cond_isProbabilityMeasure (clause_word_positive_mark_support a.1)
      exact (Measure.isProbabilityMeasure_map_iff (μ:=(clauseFixedCavity d y).prod N)
        (clauseContinuationRead_measurable d (knownClauseParent d a.2)).aemeasurable).mpr inferInstance

def localBill (d : ℕ) (s : Bool) (x : VariableLabel d) (y : ClauseLabel d) :=
  let M := actualFixedEdgeJoint d x y
  physicalEdgeJoint (variableLabelCell d x ×ˢ clauseLabelCell d y) *
    (if s then klDiv (M.map Prod.snd) (clauseFixedCavity d y)
    else klDiv (M.map Prod.fst) (variableFixedCavity d x))

theorem effective_payment (s : Bool) (a : SignedLiteralEdgeReport d) (ha : Live a) :
    (nativeLiteralWordSides d).portMass a * klDiv (actualDraw s a) (effectiveDraw s a) ≤
      signIntensity a.1 * localBill d s (edgeLastVariable d a.2) (edgeLastClause d a.2) := by
  have hc : wordSocketLaw (actualClauseSignedWordLaw d) {a} ≠ 0 := by
    rw [actualClauseSigned_socket]; exact ha
  have hv : wordSocketLaw (actualVariableSignedWordLaw d) {a} ≠ 0 := by
    rw [actualVariableSigned_socket]; exact ha
  obtain ⟨hp,_,hx,hy⟩ := reachedSignedClause_cell_valid d a.1 a.2 hc
  let x := edgeLastVariable d a.2
  let y := edgeLastClause d a.2
  let M := actualFixedEdgeJoint d x y
  let _ : IsFiniteMeasure M := by unfold M actualFixedEdgeJoint; infer_instance
  let _ : IsProbabilityMeasure (clauseFixedCavity d y) := cond_isProbabilityMeasure hy
  let _ : IsProbabilityMeasure (variableFixedCavity d x) := cond_isProbabilityMeasure hx
  rw [livePortMass_physical d a ha,mul_assoc]
  refine mul_le_mul_right ?_ _
  unfold localBill
  refine mul_le_mul_right ?_ _
  unfold actualDraw effectiveDraw
  cases s
  · simp only [Bool.false_eq_true,↓reduceIte,hx,nativeLiteralWordSides_apply_variable]
    rw [variable_markContinuation_actual d a.1 a.2 hv]
    exact klDiv_comp_right_le (M.map Prod.fst) (variableFixedCavity d x) _
  · simp only [↓reduceIte,hy,nativeLiteralWordSides_apply_clause]
    rw [clause_markContinuation_literal_actual d a.1 a.2 hp hc]
    let N := ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign a.1)
    let _ : IsFiniteMeasure clausePortMarkIntensity := by
      unfold clausePortMarkIntensity clauseSignLaw
      infer_instance
    let _ : IsProbabilityMeasure N := cond_isProbabilityMeasure (clause_word_positive_mark_support a.1)
    let V := M.map Prod.snd
    let _ : IsFiniteMeasure V := Measure.isFiniteMeasure_map _ _
    exact (klDiv_map_le (V.prod N) ((clauseFixedCavity d y).prod N)
      (clauseContinuationRead_measurable d (knownClauseParent d a.2))).trans_eq
      (klDiv_prod_same_probability _ _ N)

#print axioms effective_payment
end Response.SATModel.ReverseReport
