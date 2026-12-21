module

public import TrueFourCycleNativeLateObservedPositions
@[expose] public section

/-! The exact earlier slot of an old read can be extracted by its
position within its own physical stage. It is not identified from
the bare action name: a later phase may read the same offer with
a different replica. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

abbrev ScopedStage (Root : Type*) (g : Graph) (os : List Offer) (B : ℕ) (Rep : Type*) :=
  PhysicalTimedStage (Call Root g os B) Rep
abbrev ScopedAct (Root : Type*) (g : Graph) (os : List Offer) (B : ℕ) :=
  Action (Call Root g os B) (Address Root g os B)

def scopedUnderlyingStageRun (seed : Finset Edge) (ban : Finset Offer) (k : ℕ)
    (x : ScopeKeys g os B ban Rep→ℝ) (J : ScopedStage Root g os B Rep) :=
  timed (x∘scopedStageClock seed ban J) catalog nextCall k J.root J.horizon

def scopedStageTag (seed : Finset Edge) (ban : Finset Offer) (J : ScopedStage Root g os B Rep)
    (a : ScopedAct Root g os B) : Observed (ScopeKeys g os B ban Rep) (ScopedAct Root g os B) :=
  (tagTimedAction a).map id (fun p=>(scopedStageClock seed ban J p.1,p.2))

def scopedFleetActions (seed : Finset Edge) (ban : Finset Offer) (k : ℕ)
    (x : ScopeKeys g os B ban Rep→ℝ) (Js : List (ScopedStage Root g os B Rep)) :=
  Js.flatMap (fun J=>(scopedUnderlyingStageRun seed ban k x J).1)

def scopedFleetObserved (seed : Finset Edge) (ban : Finset Offer) (k : ℕ)
    (x : ScopeKeys g os B ban Rep→ℝ) (Js : List (ScopedStage Root g os B Rep)) :=
  Js.flatMap (fun J=>(scopedUnderlyingStageRun seed ban k x J).1.map (scopedStageTag seed ban J))

theorem scoped_fleet_observed_length
    (seed : Finset Edge) (ban : Finset Offer) (k : ℕ)
    (x : ScopeKeys g os B ban Rep→ℝ) (Js : List (ScopedStage Root g os B Rep)) :
    (scopedFleetObserved seed ban k x Js).length=(scopedFleetActions seed ban k x Js).length := by
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    unfold scopedFleetObserved scopedFleetActions at ih ⊢
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih]

theorem scoped_answer_history_observed_as_fleet
    (seed : Finset Edge) (ban : Finset Offer) (k : ℕ)
    (x : ScopeKeys g os B ban Rep→ℝ) (Js : List (ScopedStage Root g os B Rep)) :
    ((scopedCatalogueAnswerHistory catalog seed ban k Js).observedRun x).1=
      scopedFleetObserved seed ban k x Js := by
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    simp only [scopedCatalogueAnswerHistory,observedRun_bind,observedRun_relabel,annotatedTimed_observed,
      mapOutcome_observed_run,scopedFleetObserved,List.flatMap_cons,List.map_map]
    rw [show ((scopedCatalogueAnswerHistory catalog seed ban k Js).observedRun x).1 =
      scopedFleetObserved seed ban k x Js from ih]
    rfl

theorem mem_take_append_head {A : Type*} (a : A) (pre post : List A) (l : ℕ) (h : pre.length<l) :
    a∈(pre++a::post).take l := by
  rw [List.take_append_eq_append_take,List.take_cons (Nat.sub_pos_of_lt h)]
  exact List.mem_append_right _ List.mem_cons_self

set_option maxHeartbeats 400000 in
theorem scoped_stage_read_before_stop_is_the_actual_slot
    (seed : Finset Edge) (ban : Finset Offer) (k : ℕ)
    (x : ScopeKeys g os B ban Rep→ℝ)
    (before after : List (ScopedStage Root g os B Rep)) (J : ScopedStage Root g os B Rep)
    (guard : List (ScopedAct Root g os B)→ScopedAct Root g os B→Bool)
    (pre post : List (ScopedAct Root g os B))
    (c : Call Root g os B) (a : Address Root g os B)
    (hAt : (scopedUnderlyingStageRun seed ban k x J).1=pre++Action.read c a::post) :
    let U := scopedCatalogueAnswerHistory catalog seed ban k (before++J::after)
    let G := U.stopAtMarkerGuard guard []
    (scopedFleetActions seed ban k x before).length+pre.length<(G.run x).1.length →
    scopedStageClock seed ban J a∈(G.queryProgram.run x).1 := by
  intro U G hCut
  let beg := scopedFleetObserved seed ban k x before ++ pre.map (scopedStageTag seed ban J)
  let tail := post.map (scopedStageTag seed ban J)++scopedFleetObserved seed ban k x after
  have hL : beg.length=(scopedFleetActions seed ban k x before).length+pre.length := by
    simp only [beg,List.length_append,List.length_map,scoped_fleet_observed_length]
  have hObs : (U.observedRun x).1=beg++Sum.inr (scopedStageClock seed ban J a,Action.read c a)::tail := by
    unfold U
    rw [scoped_answer_history_observed_as_fleet]
    unfold scopedFleetObserved beg tail
    simp only [List.flatMap_append,List.flatMap_cons,hAt,List.map_append,List.map_cons,
      List.append_assoc,scopedStageTag,tagTimedAction,Sum.map_inr,List.cons_append]
    rfl
  apply actual_ask_in_observed_list_is_queried G x _ (Action.read c a)
  change _∈((U.stopAtMarkerGuard guard []).observedRun x).1
  rw [marker_guard_observed_are_exact_initial_take,hObs]
  apply mem_take_append_head
  rwa [hL]

set_option maxHeartbeats 400000 in
theorem scoped_stage_captured_old_assay_transfer_same_slot
    (seed : Finset Edge) (ban : Finset Offer) (k : ℕ)
    (x y : ScopeKeys g os B ban Rep→ℝ)
    (before after : List (ScopedStage Root g os B Rep)) (J : ScopedStage Root g os B Rep)
    (guard : List (ScopedAct Root g os B)→ScopedAct Root g os B→Bool)
    (pre post : List (ScopedAct Root g os B))
    (c : Call Root g os B) (a : Address Root g os B)
    (hAt : (scopedUnderlyingStageRun seed ban k x J).1=pre++Action.invoke c a::post)
    (hRaw : ¬RawReach (x∘scopedStageClock seed ban J) catalog nextCall k J.root J.horizon) :
    let U := scopedCatalogueAnswerHistory catalog seed ban k (before++J::after)
    let G := U.stopAtMarkerGuard guard []
    let X := x∘scopedStageClock seed ban J
    let Y := y∘scopedStageClock seed ban J
    (scopedFleetActions seed ban k x before).length+pre.length≤(G.run x).1.length →
    (∀ p∈(G.queryProgram.run x).1,x p=y p) →
    (timed Y catalog nextCall k c (Y a)).2=true ∧
    (timed Y catalog nextCall k c (Y a)).1⊆pre ∧
    timed X catalog nextCall k c (X a)=timed Y catalog nextCall k c (Y a) := by
  intro U G X Y hBefore hPin
  have hPins (b : Call Root g os B) (o : Address Root g os B) (ho : Action.read b o∈pre) :
      X o=Y o := by
    obtain ⟨s,t,ht⟩ := List.append_of_mem ho
    have hPos : (scopedUnderlyingStageRun seed ban k x J).1=s++Action.read b o::(t++Action.invoke c a::post) := by
      rw [hAt,ht]
      simp only [List.append_assoc,List.cons_append]
    have hLen : pre.length=s.length+(t.length+1) := by
      simpa only [List.length_append,List.length_cons] using congrArg List.length ht
    apply hPin
    apply scoped_stage_read_before_stop_is_the_actual_slot seed ban k x before after J guard s _ b o hPos
    change (scopedFleetActions seed ban k x before).length+s.length<(G.run x).1.length
    omega
  have hCa := timed_causal X catalog nextCall k J.root J.horizon ({J.root},∅) (Set.mem_singleton _)
  change Causal nextCall ({J.root},∅) (scopedUnderlyingStageRun seed ban k x J).1 at hCa
  rw [hAt] at hCa
  exact actual_captured_positive_assay_replays_on_old_read_pins X Y catalog nextCall k J.root J.horizon
    hRaw hAt (hPins c a hCa.invoke_has_read) hPins

end
end JSP960.TrueFourCycle
