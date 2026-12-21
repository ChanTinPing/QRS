module

public import SATEnergyNominalQueueStep
@[expose] public section

/-!
# Replay an actual physical prefix with only marked reports

A live repeated-owner edge produces an explicit aborted record, not
an invented new node. Idle padding is explicitly distinguished.
The full semantic state (physical visited owners and queue) is kept
in the paid actual prefix; only the nominal queue and transcript
survive on the replacement side.
-/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge
open SocketQueue

inductive NominalEvent (X : Type) (u : ℕ)
  | idle
  | abort
  | got (z : SideMark X u)

variable {X : Type} {n u p : ℕ} (v : Inventory p u) (tape : Fin n → X)

def actualNominalEvent (q : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    (e : MacroSocket n u × MacroSocket n u) : NominalEvent X u :=
  match q.todo with
  | [] => .idle
  | (s,_)::_ =>
    if e.1≠s ∨ macroOwnerOf v e.2∈q.owners then .abort else .got (sideMark tape e.2)

def nominalAdvance (q : List (SideMark X u×ℕ)) (e : NominalEvent X u) :
    List (SideMark X u×ℕ) :=
  nominalQueueStep v q (match e with | .got z => some z | _ => none)

theorem actualNominalAdvance (q : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    (e : MacroSocket n u × MacroSocket n u) :
    markQueue tape (stepQueue (macroOwnerOf v) (macroOwnerSockets v) q e).todo =
      nominalAdvance v (markQueue tape q.todo) (actualNominalEvent v tape q e) := by
  rcases q with ⟨todo,seen⟩
  cases todo with
  | nil => rfl
  | cons a tail =>
    rcases a with ⟨x,d⟩
    by_cases hx : e.1=x
    · rw [actualStep_mark_queue v tape _ _ (fun z r t h => by
          have h₁ : (x,d)=(z,r) := List.cons.inj h |>.1
          exact hx.trans (congrArg Prod.fst h₁))]
      by_cases hy : macroOwnerOf v e.2∈seen
      · simp [nominalAdvance,actualNominalEvent,hx,hy]
      · simp [nominalAdvance,actualNominalEvent,hx,hy]
    · simp [SocketQueue.stepQueue,SocketQueue.stopped,actualNominalEvent,hx,
        markQueue,nominalAdvance,nominalQueueStep]

def physicalMarkReportStep (p : SocketQueue (MacroSocket n u) (MacroOwner n u p) × List (NominalEvent X u))
    (e : MacroSocket n u × MacroSocket n u) :=
  (stepQueue (macroOwnerOf v) (macroOwnerSockets v) p.1 e,p.2++[actualNominalEvent v tape p.1 e])

theorem actualNominal_replay (q : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    (trace : List (MacroSocket n u×MacroSocket n u)) :
    let d := trace.foldl (physicalMarkReportStep v tape) (q,[])
    markQueue tape d.1.todo = d.2.foldl (nominalAdvance v) (markQueue tape q.todo) := by
  dsimp only
  induction trace using List.reverseRecOn with
  | nil => rfl
  | append_singleton tr e ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,physicalMarkReportStep]
    rw [← ih]
    exact actualNominalAdvance v tape _ _

#print axioms actualNominal_replay
end Response.SATModel.EnergyBridge
