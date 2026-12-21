module

public import SATEnergyStoredFailure
public import SATEnergyFactoryCappedWindow
@[expose] public section

/-! Capped trial assignment: one real marked matching window contains every
input to the original root failure test. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge
open SocketQueue

def liveClauseReadSet {V C S : Type} [Fintype C] (W : RepairClockInput V C)
    (mate : S → S) (src : C → Fin 3 → S) (tr : List (S×S)) : Finset C :=
  univ.filter fun c => W.active c ∧
    ∀ j, (src c j,mate (src c j))∈tr ∨ (mate (src c j),src c j)∈tr

theorem clauseFailure_of_complete_live_read {V C S : Type} [Fintype C]
    (W : RepairClockInput V C) (mate : S → S) (src : C → Fin 3 → S) (tr : List (S×S))
    (caps : List ℕ) (c : C) (active : W.active c)
    (h : ∀ k : Fin 3, ∀ e∈W.clauseBall (W.port c k).1 caps.sum, ∀ j : Fin 3,
      (src e j,mate (src e j))∈tr ∨ (mate (src e j),src e j)∈tr) :
    let Q := liveClauseReadSet W mate src tr
    ∃ r : {e // e∈Q}, r.val=c ∧
      W.clauseFailure caps c=(W.storedClock Q ∅).clauseFailure caps r := by
  let Q := liveClauseReadSet W mate src tr
  have hQ (k : Fin 3) : W.clauseBall (W.port c k).1 caps.sum⊆(Q : Set C) := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,memClauseBall_active W he,h k e he⟩
  have hroot : c∈W.clauseBall (W.port c 0).1 caps.sum :=
    (W.ball_mono _ (Nat.zero_le _)) ⟨active,0,rfl⟩
  have hc : c∈Q := hQ 0 hroot
  exact ⟨⟨c,hc⟩,rfl,W.clauseFailure_from_stored_window Q ∅ caps c hc hQ⟩

variable {α : ℝ} {A X D : Type} [Fintype A] [Nonempty A] [Fintype X] [Fintype D]
variable {u p : ℕ} [NeZero u] (hα : 0<α)
variable (G : Garden A X D (u*3)) (v : Inventory p u) (hfit : (p:ℝ)*α≤u)
variable (t : ℕ)

theorem factoryRoot_failure_from_one_window
    (w : repeatedPhysical hα G v hfit t) (hw : typedFit (repeatedWordFactory hα G v hfit) t w)
    (hard : Fin (population α u t) → Option Bool) (row : Fin (population α u t) → ℕ → Option Bool×Bool)
    (fallback : Fin (population α u t) → Bool) (caps : List ℕ)
    (i : Fin (t^400)) (j : Fin u) (dummy : MacroSocket (t^400) u) (L : ℕ)
    (hL : queuePotential (max 3 (u*3)) (macroClauseRoot v i j (2*caps.sum+2))≤L)
    (good : LiteralNoAbort (macroOwnerOf v) (macroOwnerSockets v) (macroClauseRoot v i j (2*caps.sum+2))
      dummy w.2.val L)
    (hactive : (factoryWithClock (repeatedWordFactory hα G v hfit) t w hard row fallback).active
      (finProdFinEquiv (i,j))) :
    let q := macroClauseRoot v i j (2*caps.sum+2)
    let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
    let tr := activeReadEdges (macroOwnerOf v) (macroOwnerSockets v) q (mateTrace w.2.val next L)
    let W := factoryWithClock (repeatedWordFactory hα G v hfit) t w hard row fallback
    let Q := liveClauseReadSet W w.2.val.mate (factoryClauseSocket t) tr
    ∃ r : {e // e∈Q}, r.val=finProdFinEquiv (i,j) ∧
      W.clauseFailure caps (finProdFinEquiv (i,j))=(W.storedClock Q ∅).clauseFailure caps r := by
  dsimp only
  apply clauseFailure_of_complete_live_read _ _ _ _ caps (finProdFinEquiv (i,j)) hactive
  exact factoryClock_ball_in_live_read hα G v hfit t w hw hard row fallback caps i j dummy L hL good hactive

#print axioms factoryRoot_failure_from_one_window
end Response.SATModel.EnergyBridge
