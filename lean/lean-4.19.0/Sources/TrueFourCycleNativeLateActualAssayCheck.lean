module

public import TrueFourCycleNativeLateRecordedAssayCheck
public import TrueFourCycleNativeLateCheckedMixedVolume
@[expose] public section

/-! Actual incoming old marks pass the old-only assay check; this
does not assume that the arbitrary defaults on missing coordinates
are themselves a valid full physical history. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

set_option maxHeartbeats 430000 in
theorem actual_old_assay_passes_the_read_only_test_before_stop
    (seed : Finset Edge) (ban : Finset Offer) (k : ℕ)
    (x : ScopeKeys g os B ban Rep→ℝ)
    (before after : List (ScopedStage Root g os B Rep)) (J : ScopedStage Root g os B Rep)
    (guard : List (ScopedAct Root g os B)→ScopedAct Root g os B→Bool)
    (pre post : List (ScopedAct Root g os B))
    (c : Call Root g os B) (a : Address Root g os B)
    (hAt : (scopedUnderlyingStageRun seed ban k x J).1=pre++Action.invoke c a::post)
    (hRaw : ¬RawReach (x∘scopedStageClock seed ban J) catalog nextCall k J.root J.horizon) :
    let U := scopedCatalogueAnswerHistory catalog seed ban k (before++J::after)
    let G := U.stopAtMarkerGuard guard []
    let key := scopedStageClock seed ban J
    let L := (G.queryProgram.run x).1
    (scopedFleetActions seed ban k x before).length+pre.length≤(G.run x).1.length →
    capturedAssayCheck catalog nextCall k c key (key a) pre (L.map (fun p=>(p,x p))) := by
  intro U G key L hBefore
  let X := x∘key
  have hPinned (b : Call Root g os B) (o : Address Root g os B) (ho : Action.read b o∈pre) :
      key o∈L := by
    obtain ⟨s,t,ht⟩ := List.append_of_mem ho
    have hPos : (scopedUnderlyingStageRun seed ban k x J).1=s++Action.read b o::(t++Action.invoke c a::post) := by
      rw [hAt,ht]
      simp only [List.append_assoc,List.cons_append]
    have hLen : pre.length=s.length+(t.length+1) := by
      simpa only [List.length_append,List.length_cons] using congrArg List.length ht
    apply scoped_stage_read_before_stop_is_the_actual_slot seed ban k x before after J guard s _ b o hPos
    change (scopedFleetActions seed ban k x before).length+s.length<(G.run x).1.length
    omega
  have hCa := timed_causal X catalog nextCall k J.root J.horizon ({J.root},∅) (Set.mem_singleton _)
  change Causal nextCall ({J.root},∅) (scopedUnderlyingStageRun seed ban k x J).1 at hCa
  rw [hAt] at hCa
  obtain ⟨hPos,hSub⟩ := actual_timed_positional_captured_prefix X catalog nextCall k J.root J.horizon hRaw hAt
  exact (captured_assay_checked_exactly_if_readable_positive catalog nextCall k c key (key a) pre L x).mpr
    ⟨hPinned c a hCa.invoke_has_read,hSub,hPos,fun b o h=>hPinned b o (hSub h)⟩

section FiniteCheckedList
variable {Q O C J : Type*} [DecidableEq Q] [Fintype J] [Fintype O] [Countable C]

def pairedOldChecks (cat : C→List O) (next : O→C)
    (fuel : J→ℕ) (caller : J→C) (key : J→O→Q) (mark : J→Q) (old : J→List (Action C O))
    (R : List (Q×ℝ)) : Bool := by
  classical
  exact decide (∀ j,capturedAssayCheck cat next (fuel j) (caller j) (key j) (mark j) (old j) R)

theorem pairedOldChecks_measurable_on_fixed_word (cat : C→List O) (next : O→C)
    (fuel : J→ℕ) (caller : J→C) (key : J→O→Q) (mark : J→Q) (old : J→List (Action C O))
    (L : List Q) :
    MeasurableSet {x : Q→ℝ |
      pairedOldChecks cat next fuel caller key mark old (L.map (fun p=>(p,x p)))=true} := by
  simp only [pairedOldChecks,decide_eq_true_eq,Set.ofPred_forall]
  exact MeasurableSet.iInter fun j=>
    capturedAssayCheck_measurable_on_fixed_word cat next (fuel j) (caller j) (key j) (mark j) (old j) L

omit [Fintype O] [Countable C] in
theorem pairedOldChecks_actual_assays_of_pass (cat : C→List O) (next : O→C)
    (fuel : J→ℕ) (caller : J→C) (key : J→O→Q) (mark : J→Q) (old : J→List (Action C O))
    (L : List Q) (x : Q→ℝ)
    (h : pairedOldChecks cat next fuel caller key mark old (L.map (fun p=>(p,x p)))=true) :
    ∀ j,let A := timed (x∘key j) cat next (fuel j) (caller j) (x (mark j));
      mark j∈L ∧ A.1⊆old j ∧ A.2=true ∧ ∀ c a,Action.read c a∈A.1→key j a∈L := by
  intro j
  have hAll : ∀ j,capturedAssayCheck cat next (fuel j) (caller j) (key j) (mark j) (old j)
      (L.map (fun p=>(p,x p))) := by
    simpa only [pairedOldChecks,decide_eq_true_eq] using h
  have hJ := hAll j
  exact (captured_assay_checked_exactly_if_readable_positive cat next (fuel j) (caller j)
    (key j) (mark j) (old j) L x).mp hJ

end FiniteCheckedList
end
end JSP960.TrueFourCycle
