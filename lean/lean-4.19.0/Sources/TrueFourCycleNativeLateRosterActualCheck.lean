module

public import TrueFourCycleNativeLateOldRosterDecodedReset
public import TrueFourCycleNativeLateActualAssayCheck
@[expose] public section

/-! Take the old paying row supplied by the actual roster and
pass it directly to the observable assay check. The length cut
selects the precise earlier phase, preserving which replica
produced the incoming clock even if another phase saw that type. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

theorem cut_of_concatenated_jobs_at_start_of_marked_phase
    (P : Presentation O C g os) (D k : ℕ)
    (before after : List (MixedJob O C V)) (J : MixedJob O C V) :
    cutMixedJobBlocks P D (before++J::after) k
      ⟨before.length,by simp only [List.length_append,List.length_cons]; omega⟩ =
      (mixedJobTrace P D J).take (k-(mixedTrace P D before).length) := by
  induction before generalizing k with
  | nil => simp [cutMixedJobBlocks,mixedTrace]
  | cons head tail ih =>
    have ha : (⟨(head::tail).length,by simp only [List.length_append,List.length_cons]; omega⟩ :
      Fin (((head::tail)++J::after).length)) =
      (⟨tail.length,by simp only [List.length_append,List.length_cons]; omega⟩ :
        Fin ((tail++J::after).length)).succ := by ext; rfl
    rw [ha]
    simp only [List.cons_append,cutMixedJobBlocks,Fin.cases_succ,ih,mixedTrace,List.length_append,Nat.sub_sub]

variable {Root Rep : Type*} {B : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

theorem cutMixedJobBlocks_cast
    (P : Presentation O C g os) (D k : ℕ)
    {Js Js' : List (MixedJob O C V)} (h : Js = Js') (j : Fin Js.length) :
    cutMixedJobBlocks P D Js k j =
      cutMixedJobBlocks P D Js' k (Fin.cast (congrArg List.length h) j) := by
  subst Js'
  rfl

theorem scoped_fleet_actions_eq_mapped_physical_trace
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (ban : Finset Offer) (k : ℕ)
    (x : ScopeKeys g os B ban Rep→ℝ) (Js : List (ScopedStage Root g os B Rep)) :
    mixedTrace (actualPresentation Root g os B hinit) k (Js.map (fromScopedStage seed ban x)) =
      scopedFleetActions seed ban k x Js := by
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    change (scopedUnderlyingStageRun seed ban k x J).1++
      mixedTrace (actualPresentation Root g os B hinit) k (Js.map (fromScopedStage seed ban x)) = _
    rw [ih]
    rfl

set_option maxHeartbeats 4400000 in
theorem captured_row_in_actual_cut_block_has_observable_positional_check
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (ban : Finset Offer) (k : ℕ)
    (x : ScopeKeys g os B ban Rep→ℝ)
    (before after : List (ScopedStage Root g os B Rep)) (J : ScopedStage Root g os B Rep)
    (guard : List (ScopedAct Root g os B)→ScopedAct Root g os B→Bool)
    (c : Call Root g os B) (a : Address Root g os B)
    (hRaw : ¬RawReach (x∘scopedStageClock seed ban J) catalog nextCall k J.root J.horizon) :
    let U := scopedCatalogueAnswerHistory catalog seed ban k (before++J::after)
    let G := U.stopAtMarkerGuard guard []
    let key := scopedStageClock seed ban J
    let L := (G.queryProgram.run x).1
    let P := actualPresentation Root g os B hinit
    let jobs := (before++J::after).map (fromScopedStage seed ban x)
    let j : Fin jobs.length := ⟨before.length,by simp only [jobs,List.length_map,List.length_append,List.length_cons]; omega⟩
    Action.invoke c a∈cutMixedJobBlocks P k jobs (G.run x).1.length j →
    key a∈L ∧ capturedAssayCheck catalog nextCall k c key (key a) (G.run x).1
      (L.map (fun p=>(p,x p))) := by
  classical
  intro U G key L P jobs j hAt
  let one := (scopedUnderlyingStageRun seed ban k x J).1
  let m := (G.run x).1.length-(scopedFleetActions seed ban k x before).length
  have hCut : Action.invoke c a∈one.take m := by
    let bef := before.map (fromScopedStage seed ban x)
    let aft := after.map (fromScopedStage seed ban x)
    let job := fromScopedStage seed ban x J
    have hJ : jobs=bef++job::aft := by
      simp only [jobs,bef,aft,job,List.map_append,List.map_cons]
    let pos : Fin ((bef++job::aft).length) :=
      ⟨bef.length,by simp only [List.length_append,List.length_cons]; omega⟩
    have hj : Fin.cast (congrArg List.length hJ) j=pos := by
      ext
      change before.length = bef.length
      simp [bef]
    have hh := cut_of_concatenated_jobs_at_start_of_marked_phase P k (G.run x).1.length bef aft job
    have hMap :
        cutMixedJobBlocks P k jobs (G.run x).1.length j =
          cutMixedJobBlocks P k (bef++job::aft) (G.run x).1.length pos := by
      exact (cutMixedJobBlocks_cast P k _ hJ j).trans (congrArg _ hj)
    rw [hMap] at hAt
    have hAt' : Action.invoke c a∈(mixedJobTrace P k job).take
        ((G.run x).1.length-(mixedTrace P k bef).length) := hh ▸ hAt
    change Action.invoke c a∈one.take ((G.run x).1.length-
      (mixedTrace (actualPresentation Root g os B hinit) k (before.map (fromScopedStage seed ban x))).length) at hAt'
    rw [scoped_fleet_actions_eq_mapped_physical_trace] at hAt'
    exact hAt'
  obtain ⟨pre,post,hPos⟩ := List.append_of_mem hCut
  obtain ⟨tail,hTail⟩ := (List.take_prefix m one)
  have hFull : one=pre++Action.invoke c a::(post++tail) := by
    rw [←hTail,hPos]
    simp only [List.append_assoc,List.cons_append]
  have hM : pre.length+1≤m := by
    have hLen : (one.take m).length=pre.length+(post.length+1) := by
      simpa only [List.length_append,List.length_cons] using congrArg List.length hPos
    rw [List.length_take] at hLen
    have hh := Nat.min_le_left m one.length
    omega
  have hBefore : (scopedFleetActions seed ban k x before).length+pre.length<(G.run x).1.length := by
    unfold m at hM
    omega
  have hCheck := actual_old_assay_passes_the_read_only_test_before_stop seed ban k x before after J guard
    pre (post++tail) c a hFull hRaw hBefore.le
  have hModel := (captured_assay_checked_exactly_if_readable_positive catalog nextCall k c key (key a)
    pre L x).mp hCheck
  have hPre : pre⊆(G.run x).1 := by
    have hU : (U.run x).1=scopedFleetActions seed ban k x (before++J::after) := by
      have hO := congrArg Prod.fst (observed_run_markers_eq_actual U x)
      unfold U at hO
      rw [scoped_answer_history_observed_as_fleet] at hO
      change (scopedFleetObserved seed ban k x (before++J::after)).map observedMarker=(U.run x).1 at hO
      rw [←hO]
      induction (before++J::after) with
      | nil => rfl
      | cons j js ih =>
        unfold scopedFleetActions scopedFleetObserved at ih ⊢
        simp only [List.flatMap_cons,List.map_append,List.map_map,ih]
        congr 1
        conv_rhs => rw [← List.map_id ((scopedUnderlyingStageRun seed ban k x j).1)]
        apply List.map_congr_left
        intro a _
        cases a <;> rfl
    have hTaken : (U.run x).1.take (G.run x).1.length=(G.run x).1 := by
      have hh := U.markerGuard_run_is_prefix guard x []
      obtain ⟨tail,ht⟩ := hh
      change (G.run x).1++tail=(U.run x).1 at ht
      rw [←ht,List.take_left]
    rw [←hTaken,hU]
    unfold scopedFleetActions
    simp only [List.flatMap_append,List.flatMap_cons]
    change pre⊆((scopedFleetActions seed ban k x before)++
      (one++scopedFleetActions seed ban k x after)).take (G.run x).1.length
    rw [List.take_append_eq_append_take]
    intro b hb
    apply List.mem_append_right
    change b∈(one++scopedFleetActions seed ban k x after).take m
    rw [hFull,List.append_assoc,List.take_append_eq_append_take,List.take_of_length_le (by omega : pre.length≤m)]
    exact List.mem_append_left _ hb
  refine ⟨hModel.1,?_⟩
  apply (captured_assay_checked_exactly_if_readable_positive catalog nextCall k c key (key a)
    (G.run x).1 L x).mpr
  exact ⟨hModel.1,hModel.2.1.trans hPre,hModel.2.2⟩

end
end JSP960.TrueFourCycle
