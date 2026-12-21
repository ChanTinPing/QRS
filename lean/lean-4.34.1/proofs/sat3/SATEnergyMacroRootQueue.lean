module

public import SATEnergyMacroSocketQueue
public import SATEnergyActualQueueCoverage
@[expose] public section

/-!
# The physical root clause initializes one honest bounded port queue

The root is not a replacement macro chosen after seeing its mate. It
is a fixed clause position of any copy. For a radius of d remaining
generations this starts exactly its three literal sockets. The old
owner set initially contains just this one clause; every future root
test is conditioned and charged relative to this same initial queue.
-/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

variable {n u p : ℕ} (v : Inventory p u)
open SocketQueue

def macroClauseRoot (i : Fin n) (j : Fin u) (d : ℕ) :
    SocketQueue (MacroSocket n u) (MacroOwner n u p) :=
  ⟨(macroOwnerSockets v (i,Sum.inl j)).map (fun s => (s,d)),{(i,Sum.inl j)}⟩

theorem macroClauseRoot_names (i : Fin n) (j : Fin u) (d : ℕ) :
    (macroClauseRoot v i j d).todo.map Prod.fst = macroOwnerSockets v (i,Sum.inl j) := by
  simp [macroClauseRoot,List.map_map,Function.comp_def]

theorem macroClauseRoot_valid (i : Fin n) (j : Fin u) (d : ℕ) :
    Valid (macroOwnerOf v) ∅ (macroClauseRoot v i j d) := by
  refine ⟨?_,?_,?_⟩
  · rw [macroClauseRoot_names]
    exact macroOwnerSockets_nodup v _
  · intro s hs
    rw [macroClauseRoot_names] at hs
    change macroOwnerOf v s∈({(i,Sum.inl j)}:Finset _) ∧ s∉(∅:Finset _)
    exact ⟨mem_singleton.mpr ((macroOwnerSockets_mem_iff v _ s).mp hs), by simp⟩
  · simp

theorem macroClauseRoot_fuel (i : Fin n) (j : Fin u) (d : ℕ) :
    queuePotential (max 3 (u*3)) (macroClauseRoot v i j d) =
      3*(max 3 (u*3)+1)^(d+1) := by
  unfold queuePotential macroClauseRoot
  simp only [List.map_map,Function.comp_def]
  rw [sum_const_names]
  simp [macroOwnerSockets]

theorem macroOwner_degree (o : MacroOwner n u p) :
    (univ.filter fun s => macroOwnerOf v s=o).card ≤ max 3 (u*3) := by
  classical
  have he : (univ.filter fun s => macroOwnerOf v s=o)=(macroOwnerSockets v o).toFinset := by
    ext s
    simp only [mem_filter,mem_univ,true_and,List.mem_toFinset,macroOwnerSockets_mem_iff]
  rw [he]
  exact (List.toFinset_card_le _).trans (macroOwnerSockets_len v o)

#print axioms macroClauseRoot_valid
#print axioms macroClauseRoot_fuel
#print axioms macroOwner_degree
end Response.SATModel.EnergyBridge