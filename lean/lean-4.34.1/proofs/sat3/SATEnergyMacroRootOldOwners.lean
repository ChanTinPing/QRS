module

public import SATEnergyMacroRootQueue
@[expose] public section

/-! The old-owner charge for the actual finite root queue, uniform in factory size. -/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.SocketQueue

variable {S V : Type} (owner : S → V) (ports : V → List S)

theorem stepQueue_owners_bound (q : SocketQueue S V) (edge : S×S) :
    (stepQueue owner ports q edge).owners.card≤q.owners.card+2 := by
  have hs : (stopped owner q edge.1 edge.2).owners.card≤q.owners.card+2 := by
    unfold stopped
    simp only
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_insert_le _ _))
  rcases q with ⟨t,s⟩
  cases t with
  | nil => exact hs
  | cons a t =>
    obtain ⟨x,d⟩ := a
    unfold stepQueue
    simp only
    split_ifs
    · exact hs
    · unfold appendFresh
      exact (Finset.card_insert_le _ _).trans (Nat.le_succ _)

theorem physicalQueue_owners_bound (q : SocketQueue S V) (tr : List (S×S)) :
    (physicalQueue owner ports q tr).owners.card≤q.owners.card+2*tr.length := by
  induction tr using List.reverseRecOn with
  | nil => simp [physicalQueue]
  | append_singleton old e ih =>
    have h := stepQueue_owners_bound owner ports (physicalQueue owner ports q old) e
    simp only [physicalQueue,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton] at h ih ⊢
    omega

theorem actualMacroRoot_old_owner_bill {n u p : ℕ} (v : Inventory p u)
    (i : Fin n) (c : Fin u) (d j : ℕ) (dummy : MacroSocket n u)
    {A : Type} {rev : A → A} {col : MacroSocket n u → A} (P : Pairing rev col) :
    let root := macroClauseRoot v i c d
    let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) root dummy
    (physicalQueue (macroOwnerOf v) (macroOwnerSockets v) root (mateTrace P next j)).owners.card≤1+2*j := by
  let root := macroClauseRoot v i c d
  let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) root dummy
  have h := physicalQueue_owners_bound (macroOwnerOf v) (macroOwnerSockets v) root (mateTrace P next j)
  simpa only [mateTrace_length,next,root,macroClauseRoot,card_singleton] using h

#print axioms actualMacroRoot_old_owner_bill
end Response.SATModel.EnergyBridge.SocketQueue
