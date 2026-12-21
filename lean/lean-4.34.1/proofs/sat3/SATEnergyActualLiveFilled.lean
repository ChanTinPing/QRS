module

public import SATEnergyActualQueueCoverage
@[expose] public section

/-!
# A live query in a good physical trace is a genuinely filled socket

On the no-abort path the returned owner is new. The live source owner
was inserted before the read, so a self-mate would be a repeated
owner. This distinguishes a genuine identified port from a value
inserted merely by an arbitrary completion of the open formula.
-/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.SocketQueue

variable {S V : Type} (owner : S → V) (ports : V → List S)
variable {A : Type} {rev : A → A} {col : S → A}

theorem scheduled_live_owner (start : SocketQueue S V) (dummy : S) (tr : List (S×S))
    (pins : Finset S) (valid : Valid owner pins (physicalQueue owner ports start tr))
    (live : (physicalQueue owner ports start tr).todo≠[]) :
    owner (scheduledSource owner ports start dummy tr)∈(physicalQueue owner ports start tr).owners := by
  let q := physicalQueue owner ports start tr
  change q.todo≠[] at live
  change Valid owner pins q at valid
  change owner (match q.todo with | [] => dummy | (x,_)::_ => x)∈q.owners
  cases he : q.todo with
  | nil => exact (live he).elim
  | cons a tail =>
    rcases a with ⟨x,d⟩
    exact (fresh_head owner valid he).2

theorem actual_live_filled (hNames : ∀ v,(ports v).Nodup)
    (hOwner : ∀ v p,p∈ports v → owner p=v)
    (start : SocketQueue S V) (h0 : Valid owner ∅ start) (dummy : S)
    (P : Pairing rev col) {N j : ℕ} (hj : j<N)
    (good : LiteralNoAbort owner ports start dummy P N)
    (live : (physicalQueue owner ports start
      (mateTrace P (scheduledSource owner ports start dummy) j)).todo≠[]) :
    ¬ P.Hole (scheduledSource owner ports start dummy
      (mateTrace P (scheduledSource owner ports start dummy) j)) := by
  let next := scheduledSource owner ports start dummy
  let tr := mateTrace P next j
  have hm := scheduled_live_owner owner ports start dummy tr _ (actualQueue_valid owner ports hNames hOwner start h0 dummy P j) live
  have hg := good j hj live
  intro hh
  have he := P.mate_hole hh
  change P.mate (next tr)=next tr at he
  change owner (P.mate (next tr))∉(physicalQueue owner ports start tr).owners at hg
  rw [he] at hg
  exact hg hm

#print axioms actual_live_filled
end Response.SATModel.EnergyBridge.SocketQueue
