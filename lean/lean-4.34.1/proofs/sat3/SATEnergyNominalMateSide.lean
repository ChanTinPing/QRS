module

public import SATEnergyNominalQueueStep
@[expose] public section

/-!
# The two orientation tags on a physical revealed mate are exact

On a successful read the opposite side is forced by the original
paired-color equality, not inferred by a fresh draw or a new
symmetry assumption.
-/
noncomputable section
open scoped Classical
open Response.ER Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge

variable {A X D : Type} [Fintype A] [Fintype X] {n u : ℕ}
variable (G : Garden A X D (u*3)) (tape : Fin n → X)

theorem actualMate_oppositeMark (P : Pairing Bipartite.flip
    (col (book G.left tape) (book G.right tape))) (x : MacroSocket n u) (h : ¬ P.Hole x) :
    sideMark tape (P.mate x)=(!(sideMark tape x).1,(sideMark tape (P.mate x)).2) := by
  apply Prod.ext
  · have he := P.typed (P.adj_mate h)
    rw [actual_sourceColour_mark G tape,actual_sourceColour_mark G tape] at he
    have hh := congrArg (fun z : Bool×A => z.1) he
    exact hh
  · rfl

#print axioms actualMate_oppositeMark
end Response.SATModel.EnergyBridge
