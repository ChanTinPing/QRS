module

public import TrueFourCycleNativeLateStageOldPins
public import TrueFourCycleNativeLateActualPrivateArm
public import TrueFourCycleNativeLateScopedActiveRoutes
public import TrueFourCycleNativeLateScopedStoppedBits
@[expose] public section

/-! The old ledger used to distinguish original physical types
is the same grouped, observable actual sweep whose unread
scope feeds the independent product kernel. This keeps both
old selected clocks and fresh private witnesses on one tape. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem AnnotatedProgram.read_and_query_program_same_slots {Q V E A : Type*}
    (P : AnnotatedProgram Q V E A) (x : Q→V) :
    (P.readProgram.run x).1=(P.queryProgram.run x).1 := by
  induction P with
  | stop a => rfl
  | emit e p ih => simpa [readProgram,queryProgram,BookSingleSurvival.Eager.run_bind,BookSingleSurvival.Program.run] using ih
  | ask q e p ih => simp [readProgram,queryProgram,BookSingleSurvival.Eager.run_bind,BookSingleSurvival.Program.run,ih]

theorem true_answer_sweep_stop_is_prefix_of_physical_jobs
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (ban : Finset Offer) (q : ℕ)
    (Js : List (ScopedStage Root g os B Rep))
    (guard : List (ScopedAct Root g os B)→ScopedAct Root g os B→Bool)
    (x : ScopeKeys g os B ban Rep→ℝ) :
    let U := scopedCatalogueAnswerHistory catalog seed ban q Js
    let V := U.stopAtMarkerGuard guard []
    (V.run x).1<+:mixedTrace (actualPresentation Root g os B hinit) q
      (Js.map (fromScopedStage seed ban x)) := by
  intro U V
  have hFull : (U.run x).1=mixedTrace (actualPresentation Root g os B hinit) q
      (Js.map (fromScopedStage seed ban x)) := by
    unfold U
    rw [←scopedTimedHistory_run_is_actual_mixed hinit seed ban q Js x,
      ←scopedCatalogueHistory_native seed ban q Js,
      ←scoped_catalogue_answer_history_erase catalog seed ban q Js,mapOutcome_run]
  rw [←hFull]
  exact U.markerGuard_run_is_prefix guard x []

set_option maxHeartbeats 2500000 in
theorem true_answer_sweep_private_cones_unread [Fintype Rep]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (q : ℕ)
    (Js : List (ScopedStage Root g os B Rep))
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[])
    (hCap : ∀ J∈Js,q+J.root.history.back.length≤B)
    (hAll : within seen g.toFinset=seed)
    (x : ScopeKeys g os B ban Rep→ℝ)
    (late : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (hNE : ∀ e w,(e,w)∈late→w≠[]) :
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let U := scopedCatalogueAnswerHistory catalog seed ban q Js
    let V := U.stopAtMarkerGuard guard []
    (∀ e w,(e,w)∈late→¬OldPrivateReadWord seed ban e (V.run x).1 w) →
    ∀ a∈(V.queryProgram.run x).1,a∈outsideSelectedPrivateCones ban late := by
  classical
  intro P guard U V hNone a ha
  have hE : (V.mapOutcome (Sum.map (fun _ : List Bool=>()) id))=
      (scopedTimedHistory seed ban q Js).stopAtMarkerGuard guard [] := by
    unfold V
    rw [←AnnotatedProgram.mapOutcome_markerGuard]
    unfold U
    rw [scoped_catalogue_answer_history_erase,scopedCatalogueHistory_native]
  have hRun : (((scopedTimedHistory seed ban q Js).stopAtMarkerGuard guard []).run x).1=(V.run x).1 := by
    rw [←hE,AnnotatedProgram.mapOutcome_run]
  have hRead : ((((scopedTimedHistory seed ban q Js).stopAtMarkerGuard guard []).readProgram).run x).1=
      (V.queryProgram.run x).1 := by
    rw [←hE,AnnotatedProgram.read_and_query_program_same_slots,AnnotatedProgram.mapOutcome_query_reads]
  apply actual_stopped_geometry_admits_deep_private_cones hinit seed seen ban q Js
    hRoot hWord hCap hAll x late hNE
  · intro e w he
    change ¬OldPrivateReadWord seed ban e (((scopedTimedHistory seed ban q Js).stopAtMarkerGuard guard []).run x).1 w
    rw [hRun]
    exact hNone e w he
  · change a∈((((scopedTimedHistory seed ban q Js).stopAtMarkerGuard guard []).readProgram).run x).1
    rwa [hRead]

end
end JSP960.TrueFourCycle
