module

public import SATEnergyCountedBorel
public import SATEnergyBareWindowProjective
@[expose] public section

/-!
# Every actual finite bare window is standard Borel

This supplies the precise space needed to condition a refined Poisson
window on its coarse window. The ordinary counts are discrete and the
only continuous coordinates at depth zero are in the unit interval.
-/
noncomputable section
namespace Response.SATModel.EnergyBridge
open MeasureTheory Response.ER

def emptyWindow : (d : ℕ) → FieldWindow d
  | 0 => Response.SAT.fullValue
  | _+1 => (⟨0,fun i => Fin.elim0 i⟩,⟨0,fun i => Fin.elim0 i⟩)

instance fieldWindow_nonempty (d : ℕ) : Nonempty (FieldWindow d) := ⟨emptyWindow d⟩

instance fieldWindow_standardBorel (d : ℕ) : StandardBorelSpace (FieldWindow d) := by
  induction d with
  | zero => exact inferInstanceAs (StandardBorelSpace UnitInterval)
  | succ d ih =>
    let _ : StandardBorelSpace (FieldWindow d) := ih
    let _ : StandardBorelSpace (CountedReport (FieldWindow d × FieldWindow d)) :=
      countedReport_standardBorel (emptyWindow d,emptyWindow d)
    exact inferInstanceAs (StandardBorelSpace
      (CountedReport (FieldWindow d × FieldWindow d) × CountedReport (FieldWindow d × FieldWindow d)))

#print axioms fieldWindow_standardBorel
end Response.SATModel.EnergyBridge
