module

public import SATEnergyNominalQueueStep
public import SATEnergyMacroRootQueue
@[expose] public section

/-! For a fixed real root, the ideal initial queue uses only its macro word
and local clause index. Physical slots are not redraws of the root. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge

def nominalClauseRoot {X : Type} {u : ℕ} (x : X) (j : Fin u) (d : ℕ) :
    List (SideMark X u×ℕ) :=
  List.ofFn (fun r : Fin 3 => ((false,x,finProdFinEquiv (j,r)),d))

theorem markQueue_macroClauseRoot {X : Type} {n u p : ℕ} (v : Inventory p u) (tape : Fin n → X)
    (i : Fin n) (j : Fin u) (d : ℕ) :
    markQueue tape (macroClauseRoot v i j d).todo=nominalClauseRoot (tape i) j d := by
  simp [markQueue,macroClauseRoot,macroOwnerSockets,nominalClauseRoot,sideMark]

#print axioms markQueue_macroClauseRoot
end Response.SATModel.EnergyBridge
