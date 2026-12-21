module

public import SATReverseClauseEntryFlip
@[expose] public section

/-! On the full ordered word erase only the sign *at* the entrance.
All other symbols and the original slot remain exactly as they were.
This covers every child response map blind to that sign. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

abbrev EntryErasure (d : ℕ) := AtWordPort (SignedLiteralEdgeReport d)

def eraseEntry (d : ℕ) (z : EntryErasure d) : EntryErasure d :=
  ⟨⟨z.1.1,fun i=>(if i=z.2 then false else (z.1.2 i).1,(z.1.2 i).2)⟩,z.2⟩

theorem erase_flip (d : ℕ) (u : ClauseHalfSnapshot d) (c : ClauseRecord)
    (z : ClauseMarkWorld) :
    eraseEntry d (clauseContinuationRead d u (c,flipEntry z))=
    eraseEntry d (clauseContinuationRead d u (c,z)) := by
  unfold eraseEntry clauseContinuationRead clauseWordFromCavityAt snapshotSignedWord flipEntry
  dsimp only
  congr 3
  funext i
  by_cases h : i=z.1 <;> simp [h]

theorem erase_clause_law (d : ℕ) (u : ClauseHalfSnapshot d) (κ : Measure ClauseRecord)
    [IsFiniteMeasure κ] (s : Bool) :
    (((κ.prod (ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign s))).map
      (clauseContinuationRead d u)).map (eraseEntry d)) =
    (((κ.prod (ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign (!s)))).map
      (clauseContinuationRead d u)).map (eraseEntry d)) := by
  let f := eraseEntry d ∘ clauseContinuationRead d u
  have hL := (MeasurePreserving.id κ).prod (flipEntry_conditioned s)
  have hm : Measurable f := (measurable_of_countable _).comp (clauseContinuationRead_measurable d u)
  have hf : f ∘ Prod.map (id : ClauseRecord→ClauseRecord) flipEntry = f :=
    funext fun p=>erase_flip d u p.1 p.2
  rw [Measure.map_map (measurable_of_countable _) (clauseContinuationRead_measurable d u),
    Measure.map_map (measurable_of_countable _) (clauseContinuationRead_measurable d u),
    ← hL.map_eq,Measure.map_map hm hL.measurable,hf]

theorem actual_clause_blind (d : ℕ) (q : LiteralEdgeReport d)
    (h : ∀ s,wordSocketLaw (actualClauseSignedWordLaw d) {(s,q)}≠0) :
    (markContinuation (actualClauseSignedWordLaw d) (true,q)).map (eraseEntry d)=
    (markContinuation (actualClauseSignedWordLaw d) (false,q)).map (eraseEntry d) := by
  rw [clause_markContinuation_decoder d true q (h true),
    clause_markContinuation_decoder d false q (h false)]
  exact erase_clause_law d _ _ true

#print axioms actual_clause_blind
end Response.SATModel.ReverseReport
