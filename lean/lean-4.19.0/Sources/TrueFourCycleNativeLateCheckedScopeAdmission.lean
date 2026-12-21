module

public import TrueFourCycleNativeLateOldMixedAssayBank
public import TrueFourCycleNativeLateScopedStoppedBits
public import TrueFourCycleNativeLateActualNamedScope
@[expose] public section

/-! The payment programme sees exactly the actual stopped answer
history's query list and geometry markers. Erasing answer bits
and adding deterministic assay checks do not read another key.
Consequently the checked event under a fixed decoded reservation
uses the same old sigma-field for the old and the fresh price. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open AnnotatedProgram Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem scoped_stopped_answer_erasure_preserves_reads_and_geometry
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (guard : List (Action (Call Root g os B) (Address Root g os B))→
      Action (Call Root g os B) (Address Root g os B)→Bool)
    (pre : CatalogTape Root g os B) (x : ScopeKeys g os B ban Rep→ℝ) :
    let U := (scopedCatalogueAnswerHistory catalog seed ban D Js).stopAtMarkerGuard guard pre
    let G := ((scopedTimedHistory seed ban D Js).stopAtMarkerGuard guard pre).readProgram
    G.run x=((U.queryProgram.run x).1,((U.run x).1,Sum.map (fun _=>()) id (U.run x).2)) := by
  intro U G
  have hErase : U.mapOutcome (Sum.map (fun _=>()) id)=
      (scopedTimedHistory seed ban D Js).stopAtMarkerGuard guard pre := by
    unfold U
    rw [←mapOutcome_markerGuard,scoped_catalogue_answer_history_erase,scopedCatalogueHistory_native]
  apply Prod.ext
  · unfold G
    rw [projected_readProgram_reads,←hErase,mapOutcome_query_reads]
  · change (G.run x).2=_
    rw [show (G.run x).2=((scopedTimedHistory seed ban D Js).stopAtMarkerGuard guard pre).run x from
      readProgram_run x _]
    exact scoped_answer_geometry_erase seed ban D Js x guard pre

theorem stopped_answer_history_admits_checked_read_reservation
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (guard : List (Action (Call Root g os B) (Address Root g os B))→
      Action (Call Root g os B) (Address Root g os B)→Bool)
    (read : Finset (ScopeKeys g os B ban Rep)) (x : ScopeKeys g os B ban Rep→ℝ)
    (check : List (ScopeKeys g os B ban Rep×ℝ)→
      CatalogTape Root g os B×(Unit⊕Action (Call Root g os B) (Address Root g os B))→Bool)
    (accept : List (ScopeKeys g os B ban Rep)×
      (CatalogTape Root g os B×(Unit⊕Action (Call Root g os B) (Address Root g os B)))→Prop) :
    let U := (scopedCatalogueAnswerHistory catalog seed ban D Js).stopAtMarkerGuard guard []
    let old := (U.queryProgram.run x).1
    let geom := ((U.run x).1,Sum.map (fun _=>()) id (U.run x).2)
    let G := ((scopedTimedHistory seed ban D Js).stopAtMarkerGuard guard []).readProgram
    (∀ a∈old,a∈read) → accept (old,geom) →
    check (old.map (fun a=>(a,x a))) geom=true →
      x∈stoppedScopeCell (recordCheckedProgram check [] G) read
        (fun z=>accept (z.1,z.2.1) ∧ z.2.2=true) := by
  intro U old geom G hRead hA hC
  have hRun : G.run x=(old,geom) :=
    scoped_stopped_answer_erasure_preserves_reads_and_geometry seed ban D Js guard [] x
  apply (checked_read_scope_accept_iff G check read accept x).mpr
  exact ⟨⟨fun a ha=>hRead a (by rwa [hRun] at ha),by rwa [hRun]⟩,by rwa [hRun]⟩

end
end JSP960.TrueFourCycle

