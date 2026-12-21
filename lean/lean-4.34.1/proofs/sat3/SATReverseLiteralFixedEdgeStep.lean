module

public import SATReverseNormalizedActualTransition
public import SATReverseActualBareMatched
@[expose] public section

/-! XXV(4) on actual depth-d truncations and the actual two bits.
No reader is permitted to see the unrelated unobserved sibling
mark separately; the clause report reads only their conjunction. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def literalVariableLabel (n : ℕ) (z : VariableRecord) : BareShape n×Bool :=
  (actualShapeReport n z.1,rootWarning z.2)

def literalClauseLabel (n : ℕ) (z : ClauseRecord) : (BareShape n×BareShape n)×Bool :=
  ((actualShapeReport n z.1.1,actualShapeReport n z.1.2),
    rootWarning z.2.1 && rootWarning z.2.2)

theorem literalVariableLabel_measurable (n : ℕ) : Measurable (literalVariableLabel n) :=
  ((actualShapeReport_measurable n).comp measurable_fst).prodMk
    (rootWarning_measurable.comp measurable_snd)

theorem literalClauseLabel_measurable (n : ℕ) : Measurable (literalClauseLabel n) := by
  refine (((actualShapeReport_measurable n).comp (measurable_fst.comp measurable_fst)).prodMk
    ((actualShapeReport_measurable n).comp (measurable_snd.comp measurable_fst))).prodMk ?_
  have hm : Measurable (fun z : ClauseRecord => (rootWarning z.2.1,rootWarning z.2.2)) :=
    (rootWarning_measurable.comp (measurable_fst.comp measurable_snd)).prodMk
      (rootWarning_measurable.comp (measurable_snd.comp measurable_snd))
  exact (measurable_of_finite (fun p : Bool×Bool => p.1 && p.2)).comp hm

def variableLabelCell (n : ℕ) (p : BareShape n×Bool) : Set VariableRecord :=
  literalVariableLabel n ⁻¹' {p}

def clauseLabelCell (n : ℕ) (p : (BareShape n×BareShape n)×Bool) : Set ClauseRecord :=
  literalClauseLabel n ⁻¹' {p}

theorem fixedEdgeLabel_transition (n : ℕ) (a : BareShape n×Bool)
    (b : (BareShape n×BareShape n)×Bool) (h : ¬ (a.2=true ∧ b.2=true))
    (ha : variableCavityRecordLaw (variableLabelCell n a)≠0)
    (hb : clauseCavityRecordLaw (clauseLabelCell n b)≠0) :
    Measure.map Prod.fst (ProbabilityTheory.cond
      (Measure.map (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord) rootedClauseWarningLaw)
      (variableLabelCell n a ×ˢ clauseLabelCell n b)) =
    normLaw ((ProbabilityTheory.cond variableCavityRecordLaw (variableLabelCell n a)).withDensity
      (fun z => ∫⁻ y,reciprocalOnly (z,y) ∂ProbabilityTheory.cond clauseCavityRecordLaw (clauseLabelCell n b))) := by
  refine literal_transition_eq_reciprocal
    ((measurableSet_singleton _).preimage (literalVariableLabel_measurable n))
    ((measurableSet_singleton _).preimage (literalClauseLabel_measurable n)) ha hb ?_
  intro p hp hFail
  apply h
  have h1 : literalVariableLabel n p.1=a := hp.1
  have h2 : literalClauseLabel n p.2=b := hp.2
  have hj1 : rootWarning p.1.2=true := hFail.1
  have hj2 : rootWarning p.2.2.1=true := hFail.2.1
  have hj3 : rootWarning p.2.2.2=true := hFail.2.2
  have ha' := (congrArg Prod.snd h1).symm
  have hb' := (congrArg Prod.snd h2).symm
  exact ⟨ha'.trans hj1,hb'.trans (by change (rootWarning p.2.2.1 && rootWarning p.2.2.2)=true; simp [hj2,hj3])⟩

#print axioms fixedEdgeLabel_transition
end Response.SATModel.ReverseReport

