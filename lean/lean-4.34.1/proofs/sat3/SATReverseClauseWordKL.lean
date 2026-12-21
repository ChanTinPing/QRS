module

public import SATReverseClauseTrueWordPush
public import SATReverseActualSocketKL
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
@[expose] public section

/-! Exact signed true next clause word at one reachable positive
public socket. The independent original marks are adjoined to
*both* whole-cavity laws, so they contribute no KL. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Set Filter InformationTheory ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem nestedJoint_eq_fixed (d : ℕ) (q : LiteralEdgeReport d)
    (hP : rootedClauseWarningLaw (rootPublicCell d q)≠0) :
    (ProbabilityTheory.cond rootedClauseWarningLaw (rootPublicCell d q)).map
      (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord) =
      actualFixedEdgeJoint d (edgeLastVariable d q) (edgeLastClause d q) := by
  have hC := rootCell_depth_suffices d q hP
  unfold actualFixedEdgeJoint
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,measure_congr hC,Measure.restrict_congr_set hC,
    Measure.map_smul _ bipartiteSplit_measurable.aemeasurable,
    ← Measure.restrict_map bipartiteSplit_measurable (splitPublicCell_measurable d q),
    ← Measure.map_apply bipartiteSplit_measurable (splitPublicCell_measurable d q)]
  rfl

theorem reachedSignedClause_cell_valid (d : ℕ) (s : Bool) (q : LiteralEdgeReport d)
    (hLive : (wordSocketLaw (actualClauseSignedWordLaw d)) {(s,q)}≠0) :
    rootedClauseWarningLaw (rootPublicCell d q)≠0 ∧
    ¬(q.2.1=true ∧ q.2.2=true) ∧
    variableCavityRecordLaw (variableLabelCell d (edgeLastVariable d q))≠0 ∧
    clauseCavityRecordLaw (clauseLabelCell d (edgeLastClause d q))≠0 := by
  have hP : rootedClauseWarningLaw (rootPublicCell d q)≠0 := by
    intro hz
    apply hLive
    rw [actualClauseSigned_socket,_root_.smul_apply,smul_eq_mul,signedActualEdgeLaw,
      Measure.map_apply (signedActualEdgeReport_measurable d) (measurableSet_singleton _)]
    have he : signedActualEdgeReport d ⁻¹' ({(s,q)} : Set (SignedLiteralEdgeReport d))=
        rootPublicCell d q ×ˢ {s} := by
      ext w
      change (w.2,literalEdgeReport d w.1)=(s,q) ↔ literalEdgeReport d w.1=q ∧ w.2=s
      rw [Prod.mk.injEq,and_comm]
    rw [he,Measure.prod_prod,hz,zero_mul,mul_zero]
  refine ⟨hP,?_⟩
  have hEq := congrArg (fun M : Measure (VariableRecord×ClauseRecord)=>M univ)
    (nestedJoint_eq_fixed d q hP)
  let _ : IsFiniteMeasure rootedClauseWarningLaw := inferInstance
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond rootedClauseWarningLaw (rootPublicCell d q)) :=
    cond_isProbabilityMeasure hP
  rw [Measure.map_apply bipartiteSplit_measurable MeasurableSet.univ,preimage_univ,measure_univ] at hEq
  by_contra hBad
  have hD : (q.2.1=true ∧ q.2.2=true) ∨
      variableCavityRecordLaw (variableLabelCell d (edgeLastVariable d q))=0 ∨
      clauseCavityRecordLaw (clauseLabelCell d (edgeLastClause d q))=0 := by
    by_contra hD
    apply hBad
    exact ⟨(fun h=>hD (Or.inl h)),(fun h=>hD (Or.inr (Or.inl h))),(fun h=>hD (Or.inr (Or.inr h)))⟩
  have hZ := physicalLabel_rectangle_dead d (edgeLastVariable d q) (edgeLastClause d q) hD
  change 1=ProbabilityTheory.cond physicalEdgeJoint
    (variableLabelCell d (edgeLastVariable d q) ×ˢ clauseLabelCell d (edgeLastClause d q)) univ at hEq
  rw [ProbabilityTheory.cond,_root_.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,hZ,mul_zero] at hEq
  exact one_ne_zero hEq

theorem clause_word_positive_mark_support (s : Bool) :
    clausePortMarkIntensity (knownClauseEntrySign s)≠0 := by
  let i : Fin 3 := 0
  let z : Fin 3→Bool := fun _=>s
  have h1 : ({(i,z)}:Set ClauseMarkWorld) ⊆ knownClauseEntrySign s := by
    intro w hw
    obtain rfl := mem_singleton_iff.mp hw
    rfl
  have h2 : clausePortMarkIntensity {(i,z)}≠0 := by
    rw [clausePortMarkIntensity,show ({(i,z)}:Set ClauseMarkWorld)={i} ×ˢ {z} by ext p; simp,
      Measure.prod_prod,Measure.count_singleton,one_mul,clauseSignLaw,Measure.pi_singleton]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    have he : probeMeasure fairBitLaw {z j}=ENNReal.ofReal (1/2:ℝ) := by
      rw [fairBitLaw_as_measure,_root_.smul_apply,smul_eq_mul,_root_.add_apply]
      cases s <;> simp [z]
    rw [he]
    norm_num
  exact fun h=>h2 (le_antisymm ((measure_mono h1).trans_eq h) bot_le)

theorem clause_markContinuation_literal_actual (d : ℕ) (s : Bool) (q : LiteralEdgeReport d)
    (hP : rootedClauseWarningLaw (rootPublicCell d q)≠0)
    (hLive : (wordSocketLaw (actualClauseSignedWordLaw d)) {(s,q)}≠0) :
    markContinuation (actualClauseSignedWordLaw d) (s,q) =
      ((((actualFixedEdgeJoint d (edgeLastVariable d q) (edgeLastClause d q)).map Prod.snd).prod
        (ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign s))).map
          (clauseContinuationRead d (knownClauseParent d q))) := by
  rw [clause_markContinuation_decoder d s q hLive,
    ← Measure.map_map measurable_snd bipartiteSplit_measurable,nestedJoint_eq_fixed d q hP]

theorem klDiv_prod_same_probability {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] (N : Measure Z)
    [IsProbabilityMeasure N] :
    klDiv (P.prod N) (Q.prod N)=klDiv P Q := by
  rw [← Measure.compProd_const,← Measure.compProd_const]
  exact klDiv_compProd_left P Q (Kernel.const X N)

theorem actual_clause_markContinuation_charge (d : ℕ) (s : Bool) (q : LiteralEdgeReport d)
    (hP : rootedClauseWarningLaw (rootPublicCell d q)≠0)
    (hLive : (wordSocketLaw (actualClauseSignedWordLaw d)) {(s,q)}≠0)
    (h : ¬(q.2.1=true ∧ q.2.2=true))
    (ha : variableCavityRecordLaw (variableLabelCell d (edgeLastVariable d q))≠0)
    (hb : clauseCavityRecordLaw (clauseLabelCell d (edgeLastClause d q))≠0) :
    let ξ := clauseFixedCavity d (edgeLastClause d q)
    let ν := variableFixedCavity d (edgeLastVariable d q)
    let N := ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign s)
    let X := interiorized clauseFieldVal
    let f := meanCompatCavity ν variableFieldVal ∘ X
    let F := ∫ z,f z ∂ξ
    ENNReal.ofReal F * klDiv (markContinuation (actualClauseSignedWordLaw d) (s,q))
      ((ξ.prod N).map (clauseContinuationRead d (knownClauseParent d q))) ≤
      ENNReal.ofReal (4*(∫ z,fieldInverse (X z) ∂ξ)*
        (∫ p,cavityPairCharge (fieldInverse ∘ X) (fun z=>(X z).val) p ∂ξ.prod ξ)) := by
  let M := actualFixedEdgeJoint d (edgeLastVariable d q) (edgeLastClause d q)
  let V := M.map Prod.snd
  let ξ := clauseFixedCavity d (edgeLastClause d q)
  let N := ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign s)
  let _ : IsFiniteMeasure M := by unfold M actualFixedEdgeJoint; infer_instance
  let _ : IsFiniteMeasure V := Measure.isFiniteMeasure_map _ _
  let _ : IsProbabilityMeasure ξ := cond_isProbabilityMeasure hb
  let _ : IsFiniteMeasure clausePortMarkIntensity := by
    unfold clausePortMarkIntensity clauseSignLaw
    infer_instance
  let _ : IsProbabilityMeasure N := cond_isProbabilityMeasure (clause_word_positive_mark_support s)
  dsimp only
  rw [clause_markContinuation_literal_actual d s q hP hLive]
  refine (mul_le_mul_right (klDiv_map_le (V.prod N) (ξ.prod N)
    (clauseContinuationRead_measurable d (knownClauseParent d q))) _).trans ?_
  rw [klDiv_prod_same_probability V ξ N]
  exact actual_clause_fixed_charge d (edgeLastVariable d q) (edgeLastClause d q) h ha hb

theorem actual_clause_markContinuation_charge_reachable (d : ℕ) (s : Bool) (q : LiteralEdgeReport d)
    (hLive : (wordSocketLaw (actualClauseSignedWordLaw d)) {(s,q)}≠0) :
    let ξ := clauseFixedCavity d (edgeLastClause d q)
    let ν := variableFixedCavity d (edgeLastVariable d q)
    let N := ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign s)
    let X := interiorized clauseFieldVal
    let f := meanCompatCavity ν variableFieldVal ∘ X
    let F := ∫ z,f z ∂ξ
    ENNReal.ofReal F * klDiv (markContinuation (actualClauseSignedWordLaw d) (s,q))
      ((ξ.prod N).map (clauseContinuationRead d (knownClauseParent d q))) ≤
      ENNReal.ofReal (4*(∫ z,fieldInverse (X z) ∂ξ)*
        (∫ p,cavityPairCharge (fieldInverse ∘ X) (fun z=>(X z).val) p ∂ξ.prod ξ)) :=
  let h := reachedSignedClause_cell_valid d s q hLive
  actual_clause_markContinuation_charge d s q h.1 hLive h.2.1 h.2.2.1 h.2.2.2

#print axioms clause_markContinuation_literal_actual
#print axioms actual_clause_markContinuation_charge_reachable
end Response.SATModel.ReverseReport
