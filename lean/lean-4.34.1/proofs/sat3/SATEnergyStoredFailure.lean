module

public import SATEnergyStoredClock
public import SATEnergyClauseClockView
@[expose] public section

/-! The entire root failure, not just three separately selected variable reads,
is a function of any single stored window containing the capped clause balls. -/
noncomputable section
open scoped Classical
open Finset
namespace Response.SATModel.EnergyBridge.RepairClockInput

variable {V C : Type} (W : RepairClockInput V C)

theorem clauseFailure_from_stored_window (Q : Finset C) (extra : Finset V)
    (caps : List ℕ) (c : C) (hc : c∈Q)
    (h : ∀ j,W.clauseBall (W.port c j).1 caps.sum ⊆ (Q : Set C)) :
    W.clauseFailure caps c=(W.storedClock Q extra).clauseFailure caps ⟨c,hc⟩ := by
  rw [W.clauseFailure_restrict_superset caps c (Q : Set C) h]
  exact View.clauseFailure_eq (W.storedClock Q extra) (W.storedClockView Q extra) caps ⟨c,hc⟩

#print axioms clauseFailure_from_stored_window
end Response.SATModel.EnergyBridge.RepairClockInput
