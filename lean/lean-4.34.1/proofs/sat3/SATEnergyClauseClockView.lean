module

public import SATEnergyClockViewEmbedding
@[expose] public section

/-!
# A single common neighborhood reports a root clause failure

One active marked view can cover the three assignment light cones.
The realized common rule then gives the same three answers and hence
the same clause test. No separately repaired endpoint is substituted.
-/
noncomputable section
open Set
namespace Response.SATModel.EnergyBridge.RepairClockInput

variable {V C : Type} (W : RepairClockInput V C)

theorem assign_restrict_superset (v : V) (caps : List ℕ) (S : Set C)
    (hS : W.clauseBall v caps.sum ⊆ S) :
    W.assign caps v = (W.restricted S).assign caps v := by
  let H : Hist C := fun _ _ => False
  have hH : W.Supported H := fun _ _ hf => hf.elim
  have hK : (W.restricted S).Supported H := fun _ _ hf => hf.elim
  have hEq : ClocksAgree (W.replay 0 caps H) ((W.restricted S).replay 0 caps H) (W.clauseBall v 0) :=
    W.replay_restrict_at v hH hK 0 0 caps (by simpa only [zero_add] using hS) (fun _ _ _ => rfl)
  have hr := W.variableReq_restrict_at v (W.graphReplay_supported 0 caps H hH)
    ((W.restricted S).graphReplay_supported 0 caps H hK) hEq
  unfold assign assignFrom
  change (match W.hard v with | some b => b | none => clockBit _ (W.variableReq (W.replay 0 caps H) v) _ _) = _
  rw [hr]
  rfl

def clauseFailure (caps : List ℕ) (c : C) : Prop :=
  ∀ j,(W.assign caps (W.port c j).1) ≠ (W.port c j).2

theorem clauseFailure_restrict_superset (caps : List ℕ) (c : C) (S : Set C)
    (hS : ∀ j,W.clauseBall (W.port c j).1 caps.sum ⊆ S) :
    W.clauseFailure caps c = (W.restricted S).clauseFailure caps c := by
  unfold clauseFailure
  change (∀ j,W.assign caps (W.port c j).1 ≠ (W.port c j).2) =
    (∀ j,(W.restricted S).assign caps (W.port c j).1 ≠ (W.port c j).2)
  simp_rw [W.assign_restrict_superset _ caps S (hS _)]

theorem View.clauseFailure_eq {V' C' : Type} {T : RepairClockInput V' C'}
    (I : View W T) (caps : List ℕ) (c : C) :
    T.clauseFailure caps (I.clauses c) = W.clauseFailure caps c := by
  unfold clauseFailure
  simp only [I.ports,I.assign_eq]

theorem compare_clause_report {V' C' VL CL : Type} (T : RepairClockInput V' C')
    {S : Set C} {S' : Set C'} (L : RepairClockInput VL CL)
    (I : View L (W.restricted S)) (J : View L (T.restricted S')) (caps : List ℕ) (c : CL)
    (hS : ∀ j,W.clauseBall (W.port (I.clauses c) j).1 caps.sum ⊆ S)
    (hS' : ∀ j,T.clauseBall (T.port (J.clauses c) j).1 caps.sum ⊆ S') :
    W.clauseFailure caps (I.clauses c) = T.clauseFailure caps (J.clauses c) := by
  rw [W.clauseFailure_restrict_superset _ _ _ hS,T.clauseFailure_restrict_superset _ _ _ hS']
  rw [View.clauseFailure_eq _ I,View.clauseFailure_eq _ J]

#print axioms assign_restrict_superset
#print axioms compare_clause_report
end Response.SATModel.EnergyBridge.RepairClockInput
