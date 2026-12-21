module

public import TrueFourCycleNativeAnswerStopLaw
public import TrueFourCycleNativeActualPinCoupling
public import TrueFourCycleNativeCleanStopProof
@[expose] public section

/-! The same adaptive, measure-preserving first-read coupling can keep
the true answer vector and its old pins simultaneously. A geometry
stop records an attempted marker, not an unqueried future answer. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram MeasureTheory JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem AnnotatedProgram.mapOutcome_query_reads {Q V E A Z : Type*}
    (f : A→Z) (P : AnnotatedProgram Q V E A) (x : Q→V) :
    ((P.mapOutcome f).queryProgram.run x).1=(P.queryProgram.run x).1 := by
  induction P with
  | stop _ => rfl
  | emit e p ih => exact ih
  | ask q e p ih => simp only [mapOutcome,queryProgram,Program.run,ih]

variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 4000000 in
theorem actual_geometry_tape_coupling_answers_effective_and_old_pins
    [Fintype Root] [Fintype Rep]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (hLen : 0<B)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[] ∧ J.root.parent=none)
    (hCap : ∀ J∈Js,D+J.root.history.back.length≤B)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed) :
    let Q := ScopeKeys g os B ban Rep
    let K := RealKeys os Rep
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let U := scopedCatalogueAnswerHistory catalog seed ban D Js
    let G := U.stopAtMarkerGuard guard []
    let E := (scopedCatalogueAnswerHistory (logicalEffectiveCatalog ban) seed ban D Js).stopAtMarkerGuard
      guard []
    ∃ F : Tape Q K ℝ→Tape Q K ℝ,
      MeasurePreserving F (PriorityClockLaw.clockMeasure clockMeasure)
        (PriorityClockLaw.clockMeasure clockMeasure) ∧
      ∀ x : Tape Q K ℝ,
        let phy := fun q=>x (.inr (scopedReplayClockPhysical ban q))
        let log := fun q=>F x (.inl q)
        G.run phy=G.run log ∧ G.run phy=E.run log ∧
        (∀ q∈(G.queryProgram.run phy).1,phy q=log q) ∧
        (∀ a,(G.run phy).2=.inl a → U.run phy=U.run log) := by
  classical
  intro Q K P guard U G E
  obtain ⟨F,hF,hPin⟩ := actual_geometry_stopped_tape_coupling_with_old_pins
    hinit seed seen ban D Js hLen hRoot hWord hCap hCanon hAll hBan
  refine ⟨F,hF,?_⟩
  intro x phy log
  let G₀ := (scopedTimedHistory seed ban D Js).stopAtMarkerGuard guard []
  have hEraseU : U.mapOutcome (fun _=>())=scopedTimedHistory seed ban D Js :=
    (scoped_catalogue_answer_history_erase catalog seed ban D Js).trans
      (scopedCatalogueHistory_native seed ban D Js)
  have hEraseG : G.mapOutcome (Sum.map (fun _=>()) id)=G₀ := by
    change (U.stopAtMarkerGuard guard []).mapOutcome _=_
    rw [←mapOutcome_markerGuard,hEraseU]
  have hPins : ∀ q∈(G.queryProgram.run phy).1,phy q=log q := by
    intro q hq
    apply (hPin x).2 q
    change q∈(G₀.readProgram.run phy).1
    rw [projected_readProgram_reads,←hEraseG,mapOutcome_query_reads]
    exact hq
  have hSame := annotated_run_of_agree_on_queries G phy log hPins
  have hEff : G.run log=E.run log :=
    actual_scoped_answer_geometry_and_effective_stop_are_identical
      hinit seed seen ban D Js hRoot (fun j hj=>(hWord j hj).1) hCanon hAll hBan log
  refine ⟨hSame,hSame.trans hEff,hPins,?_⟩
  intro a ha
  have hb : (G.run log).2=.inl a := (congrArg Prod.snd hSame).symm.trans ha
  exact (marker_guard_completed_exact guard phy [] U a ha).trans
    ((congrArg (fun z=> (z.1,a)) hSame).trans
      (marker_guard_completed_exact guard log [] U a hb).symm)

end
end JSP960.TrueFourCycle
