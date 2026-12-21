module

public import SATReverseLiteralFixedEdgeStep
@[expose] public section

/-! Every positive-mass *actual* nested socket symbol gives the
ordinary reciprocal conditional transition. The redundant shallower
records and the two-bit legality are checked under the original law. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def edgeLastSymbol (n : ℕ) (q : LiteralEdgeReport n) : BareEdgeLevel n×(Bool×Bool) :=
  (q.1 (Fin.last n),q.2)

def edgeLastVariable (n : ℕ) (q : LiteralEdgeReport n) : BareShape n×Bool :=
  ((edgeLastSymbol n q).1.1,q.2.1)

def edgeLastClause (n : ℕ) (q : LiteralEdgeReport n) : (BareShape n×BareShape n)×Bool :=
  (((edgeLastSymbol n q).1.2.1,(edgeLastSymbol n q).1.2.2),q.2.2)

def rootPublicCell (n : ℕ) (q : LiteralEdgeReport n) : Set LiteralEdgeWorld :=
  literalEdgeReport n ⁻¹' {q}

def splitPublicCell (n : ℕ) (q : LiteralEdgeReport n) : Set (VariableRecord×ClauseRecord) :=
  variableLabelCell n (edgeLastVariable n q) ×ˢ clauseLabelCell n (edgeLastClause n q)

theorem splitPublicCell_measurable (n : ℕ) (q : LiteralEdgeReport n) : MeasurableSet (splitPublicCell n q) :=
  ((measurableSet_singleton _).preimage (literalVariableLabel_measurable n)).prod
    ((measurableSet_singleton _).preimage (literalClauseLabel_measurable n))

theorem rootCell_depth_suffices (n : ℕ) (q : LiteralEdgeReport n)
    (hP : rootedClauseWarningLaw (rootPublicCell n q)≠0) :
    rootPublicCell n q =ᵐ[rootedClauseWarningLaw]
      (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord) ⁻¹' splitPublicCell n q := by
  have hOK : q=literalEdgeReportFromLast n (edgeLastSymbol n q) := by
    by_contra hn
    apply hP
    rw [show rootedClauseWarningLaw (rootPublicCell n q)=rootedClauseWarningLaw ∅ from
      measure_congr (by
        filter_upwards [literalEdgeReportFromLast_ae n] with w hw
        constructor
        · intro h
          have hEq : literalEdgeReport n w=q := h
          apply False.elim
          apply hn
          calc q = literalEdgeReport n w := hEq.symm
               _ = literalEdgeReportFromLast n (edgeLastSymbol n (literalEdgeReport n w)) := hw
               _ = _ := by rw [hEq]
        · simp),measure_empty]
  filter_upwards [literalEdgeReportFromLast_ae n] with w hw
  have hel : edgeLastSymbol n (literalEdgeReport n w)=(literalEdgeBareRead n w,literalEdgeBits w) := rfl
  have heq :
      w ∈ (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord) ⁻¹' splitPublicCell n q
        ↔ edgeLastSymbol n (literalEdgeReport n w)=edgeLastSymbol n q := by
    change (literalVariableLabel n (bipartiteSplit w).1=edgeLastVariable n q ∧
      literalClauseLabel n (bipartiteSplit w).2=edgeLastClause n q) ↔ _
    rw [hel]
    unfold literalVariableLabel literalClauseLabel literalEdgeBareRead literalEdgeBits
      edgeLastVariable edgeLastClause bipartiteSplit actualShapeReport
    rw [show edgeLastSymbol n q =
      (((edgeLastSymbol n q).1.1,(edgeLastSymbol n q).1.2.1,(edgeLastSymbol n q).1.2.2),(q.2.1,q.2.2)) from rfl]
    simp only [Prod.mk.injEq]
    tauto
  rw [heq]
  change literalEdgeReport n w=q ↔ _
  refine ⟨fun h => congrArg _ h,fun h => ?_⟩
  exact hw.trans ((congrArg (literalEdgeReportFromLast n) h).trans hOK.symm)

theorem nestedFixedLabel_transition (n : ℕ) (q : LiteralEdgeReport n)
    (hP : rootedClauseWarningLaw (rootPublicCell n q)≠0) :
    let s := variableLabelCell n (edgeLastVariable n q)
    let t := clauseLabelCell n (edgeLastClause n q)
    Measure.map Prod.fst
      (Measure.map (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord)
        (ProbabilityTheory.cond rootedClauseWarningLaw (rootPublicCell n q))) =
    normLaw ((ProbabilityTheory.cond variableCavityRecordLaw s).withDensity
      (fun z=>∫⁻ y,reciprocalOnly (z,y) ∂ProbabilityTheory.cond clauseCavityRecordLaw t)) := by
  let s := variableLabelCell n (edgeLastVariable n q)
  let t := clauseLabelCell n (edgeLastClause n q)
  let M := Measure.map (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord) rootedClauseWarningLaw
  have hA : M (s×ˢt)≠0 := by
    have he := measure_congr (rootCell_depth_suffices n q hP)
    rw [← Measure.map_apply bipartiteSplit_measurable (splitPublicCell_measurable n q)] at he
    exact he ▸ hP
  have hc :
      Measure.map (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord)
        (ProbabilityTheory.cond rootedClauseWarningLaw (rootPublicCell n q)) =
      ProbabilityTheory.cond M (s×ˢt) := by
    have hC := rootCell_depth_suffices n q hP
    rw [ProbabilityTheory.cond,ProbabilityTheory.cond,measure_congr hC,Measure.restrict_congr_set hC,
      Measure.map_smul _ bipartiteSplit_measurable.aemeasurable,
      ← Measure.restrict_map bipartiteSplit_measurable (splitPublicCell_measurable n q),
      ← Measure.map_apply bipartiteSplit_measurable (splitPublicCell_measurable n q)]
    rfl
  have hs : MeasurableSet s := (measurableSet_singleton _).preimage (literalVariableLabel_measurable n)
  have ht : MeasurableSet t := (measurableSet_singleton _).preimage (literalClauseLabel_measurable n)
  have hzero (hZ : (variableCavityRecordLaw.prod clauseCavityRecordLaw) (s×ˢt)=0) : False := by
    apply hA
    unfold M
    rw [split_rootedActualEdge,withDensity_apply _ (hs.prod ht),
      Measure.restrict_eq_zero.mpr hZ,lintegral_zero_measure]
  have hS : variableCavityRecordLaw s≠0 := by
    intro hZ
    exact hzero (by rw [Measure.prod_prod,hZ,zero_mul])
  have hT : clauseCavityRecordLaw t≠0 := by
    intro hZ
    exact hzero (by rw [Measure.prod_prod,hZ,mul_zero])
  have hlegal : ¬(q.2.1=true ∧ q.2.2=true) := by
    intro hbad
    apply hA
    unfold M
    rw [split_rootedActualEdge,withDensity_apply _ (hs.prod ht)]
    have hE : edgeReadWeight =ᵐ[(variableCavityRecordLaw.prod clauseCavityRecordLaw).restrict (s×ˢt)] 0 := by
      filter_upwards [ae_restrict_mem (hs.prod ht)] with w hw
      have h1 : literalVariableLabel n w.1=edgeLastVariable n q := hw.1
      have h2 : literalClauseLabel n w.2=edgeLastClause n q := hw.2
      have e1 : rootWarning w.1.2=true := (congrArg Prod.snd h1).trans hbad.1
      have e2 : (rootWarning w.2.2.1 && rootWarning w.2.2.2)=true := (congrArg Prod.snd h2).trans hbad.2
      have hFail : (joinActualEdge w).2∈allFalseMarks :=
        ⟨e1,(Bool.and_eq_true_iff.mp e2).1,(Bool.and_eq_true_iff.mp e2).2⟩
      change allFalseMarksᶜ.indicator (fun _ : MarkedTriple =>
        (edgeNormalizer (joinActualEdge w).1)⁻¹) (joinActualEdge w).2=0
      exact indicator_of_notMem (show (joinActualEdge w).2∉allFalseMarksᶜ from not_not_intro hFail) _
    rw [lintegral_congr_ae hE]
    simp
  dsimp only
  rw [hc]
  exact fixedEdgeLabel_transition n (edgeLastVariable n q) (edgeLastClause n q) hlegal hS hT

#print axioms rootCell_depth_suffices
#print axioms nestedFixedLabel_transition
end Response.SATModel.ReverseReport

