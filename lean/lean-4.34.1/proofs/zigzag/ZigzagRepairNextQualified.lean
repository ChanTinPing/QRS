module

public import ZigzagRepairNextSiteWindow
public import ZigzagTransShortReady
@[expose] public section

/-! The transition-phase trial meets the conditional budget outside
a set of graphs of vanishing probability. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue

theorem qualified_window {u a : ℕ → ℕ} {ε : ℝ} (h : Peak u a (4/3)) (ep : 0 < ε) :
    rare (u:=u) fun i => univ.filter (fun G : Graph (u i) => ¬ Qualified G (a i) ε) :=
  qualified_of_ready h (short_ready h ep)

#print axioms qualified_window

end Response.Zigzag.Replica.FibreRepair.Transition