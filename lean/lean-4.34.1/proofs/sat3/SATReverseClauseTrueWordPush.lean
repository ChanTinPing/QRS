module

public import SATReverseClauseWordReroot
public import SATReverseNestedActualTransition
@[expose] public section

/-! The actual original clause-word continuation is the exact
pushforward of the typed legal edge fibre and only the independent
original port/sign factor conditioned on the displayed sign. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory Filter
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def knownClauseEntrySign (s : Bool) : Set ClauseMarkWorld := {p | p.2 p.1=s}

theorem knownClauseEntrySign_measurable (s : Bool) : MeasurableSet (knownClauseEntrySign s) :=
  (Set.to_countable _).measurableSet

def knownClauseParent (d : ℕ) (q : LiteralEdgeReport d) : ClauseHalfSnapshot d :=
  (fun k=>(q.1 k).1,q.2.1)

def clauseContinuationRead (d : ℕ) (parent : ClauseHalfSnapshot d)
    (p : ClauseRecord×ClauseMarkWorld) : AtWordPort (SignedLiteralEdgeReport d) :=
  clauseWordFromCavityAt d p.2.1 parent (p.1,p.2.2)

theorem clauseContinuationRead_measurable (d : ℕ) (parent : ClauseHalfSnapshot d) :
    Measurable (clauseContinuationRead d parent) := by
  let G := fun p : Fin 3×(ClauseRecord×(Fin 3→Bool))=>clauseWordFromCavityAt d p.1 parent p.2
  have hg : Measurable G := measurable_from_prod_countable_right fun i =>
    clauseWordFromCavityAt_measurable d i parent
  exact hg.comp ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

theorem literalFront_back {A : Type} (i : Fin 3) (s : LiteralTriple A) :
    literalFront i (literalBack i s)=s := by
  unfold literalFront literalBack
  split
  · rfl
  · split <;> rfl

theorem rerootedClauseWord_start (d : ℕ) (w : LiteralEdgeWorld×ClauseMarkWorld) :
    atPortLabel (rerootedClauseWord d w)=(w.2.2 w.2.1,literalEdgeReport d w.1) := by
  change (w.2.2 w.2.1,snapshotEdgeReport d
    (literalFront w.2.1 (literalBack w.2.1 (clauseNativeSnapshots d w.1))))=_
  rw [literalFront_back,snapshotEdgeReport_actual]

theorem cond_smul_positive {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {s : Set Ω}
    (_hs : MeasurableSet s) {c : ℝ≥0∞} (h0 : c≠0) (hT : c≠∞) :
    ProbabilityTheory.cond (c • μ) s=ProbabilityTheory.cond μ s := by
  have hNorm (R : Measure Ω) : ProbabilityTheory.cond R s=normLaw (R.restrict s) := by
    rw [ProbabilityTheory.cond,normLaw,Measure.restrict_apply_univ]
  rw [hNorm,hNorm,Measure.restrict_smul]
  exact normLaw_smul _ h0 hT

private theorem boundaryDensity_pos : 0<Boundary.density := by
  have h := Boundary.rate_pos
  change 0<3*Boundary.density/2 at h
  linarith

instance clausePortMarkIntensity_finite : IsFiniteMeasure clausePortMarkIntensity := by
  let _ : ∀ i : Fin 3,IsProbabilityMeasure (probeMeasure fairBitLaw) := fun _=>inferInstance
  unfold clausePortMarkIntensity clauseSignLaw
  infer_instance

theorem clause_markContinuation_as_physical (d : ℕ) (sign : Bool) (q : LiteralEdgeReport d)
    (hLive : (wordSocketLaw (actualClauseSignedWordLaw d)) {(sign,q)}≠0) :
    markContinuation (actualClauseSignedWordLaw d) (sign,q) =
      ((ProbabilityTheory.cond rootedClauseWarningLaw (rootPublicCell d q)).prod
        (ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign sign))).map
          (rerootedClauseWord d) := by
  let E := (atPortLabel : AtWordPort (SignedLiteralEdgeReport d)→SignedLiteralEdgeReport d) ⁻¹' {(sign,q)}
  have hE : MeasurableSet E := (measurable_of_countable _ ) (measurableSet_singleton _)
  rw [markContinuation,ite_eq_right hLive,actualClauseAtPort_rerooted,
    cond_smul_positive _ hE (ENNReal.ofReal_pos.mpr boundaryDensity_pos).ne' ENNReal.ofReal_ne_top,
    cond_map_to_report _ (rerootedClauseWord_measurable d) hE]
  have hF : rerootedClauseWord d ⁻¹' E=rootPublicCell d q ×ˢ knownClauseEntrySign sign := by
    ext p
    change atPortLabel (rerootedClauseWord d p)=(sign,q) ↔
      literalEdgeReport d p.1=q ∧ p.2.2 p.2.1=sign
    rw [rerootedClauseWord_start,Prod.mk.injEq,and_comm]
  rw [hF]
  have hQ : MeasurableSet (rootPublicCell d q) :=
    (measurableSet_singleton _).preimage (literalEdgeReport_measurable d)
  rw [← cond_product_rect rootedClauseWarningLaw clausePortMarkIntensity hQ
    (knownClauseEntrySign_measurable sign)]

theorem clause_markContinuation_decoder (d : ℕ) (sign : Bool) (q : LiteralEdgeReport d)
    (hLive : (wordSocketLaw (actualClauseSignedWordLaw d)) {(sign,q)}≠0) :
    markContinuation (actualClauseSignedWordLaw d) (sign,q) =
      (((ProbabilityTheory.cond rootedClauseWarningLaw (rootPublicCell d q)).map
        (Prod.snd ∘ (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord))).prod
        (ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign sign))).map
          (clauseContinuationRead d (knownClauseParent d q)) := by
  let M := ProbabilityTheory.cond rootedClauseWarningLaw (rootPublicCell d q)
  let N := ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign sign)
  let f := Prod.snd ∘ (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord)
  have hf : Measurable f := measurable_snd.comp bipartiteSplit_measurable
  have hQ : MeasurableSet (rootPublicCell d q) :=
    (measurableSet_singleton _).preimage (literalEdgeReport_measurable d)
  have hA : ∀ᵐ w ∂M,literalEdgeReport d w=q := by
    change ∀ᵐ w ∂((rootedClauseWarningLaw (rootPublicCell d q))⁻¹ •
      rootedClauseWarningLaw.restrict (rootPublicCell d q)),literalEdgeReport d w=q
    exact Measure.ae_smul_measure (ae_restrict_mem hQ) _
  rw [clause_markContinuation_as_physical d sign q hLive]
  change (M.prod N).map (rerootedClauseWord d) =
    ((M.map f).prod N).map (clauseContinuationRead d (knownClauseParent d q))
  have hMap := Measure.map_prod_map M N hf (measurable_id : Measurable (id : ClauseMarkWorld→ClauseMarkWorld))
  rw [Measure.map_id] at hMap
  rw [hMap,
    Measure.map_map (clauseContinuationRead_measurable d _) (hf.prodMap measurable_id)]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA] with p hp
  have hP := clauseParentSnapshot_fixed d p.1 hp
  unfold rerootedClauseWord clauseContinuationRead f
  rw [hP]
  rfl

#print axioms clause_markContinuation_as_physical
#print axioms clause_markContinuation_decoder
end Response.SATModel.ReverseReport
