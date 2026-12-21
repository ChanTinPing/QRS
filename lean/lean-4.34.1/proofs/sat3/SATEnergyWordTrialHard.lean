module

public import SATEnergyFormulaPhysicalPorts
@[expose] public section

/-! The actual finite trial hard data is read from the literal macro word at
each represented variable; unused population slots need no invented mark. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge

variable {α : ℝ} {A X D : Type} [Fintype A] [Nonempty A] [Fintype X] [Fintype D]
variable {u p : ℕ} [NeZero u] (hα : 0<α)
variable (G : Garden A X D (u*3)) (v : Inventory p u) (hfit : (p:ℝ)*α≤u)
variable (t : ℕ)

def wordTrialHard (w : repeatedPhysical hα G v hfit t) (hardWord : X → Fin p → Option Bool)
    (x : Fin (population α u t)) : Option Bool :=
  let f := macroNames (repeat_fits_population hα p u t hfit)
  if h : ∃ ij : Fin (t^400)×Fin p,f ij=x then
    hardWord (w.1.1 (Classical.choose h).1) (Classical.choose h).2
  else none

theorem wordTrialHard_names (w : repeatedPhysical hα G v hfit t) (hardWord : X → Fin p → Option Bool)
    (ij : Fin (t^400)×Fin p) :
    wordTrialHard hα G v hfit t w hardWord (macroNames (repeat_fits_population hα p u t hfit) ij) =
      hardWord (w.1.1 ij.1) ij.2 := by
  let f := macroNames (repeat_fits_population hα p u t hfit)
  let h : ∃ k : Fin (t^400)×Fin p,f k=f ij := ⟨ij,rfl⟩
  unfold wordTrialHard
  dsimp only
  rw [dite_eq_left h,f.injective (Classical.choose_spec h)]

theorem wordTrialHard_filled (w : repeatedPhysical hα G v hfit t)
    (hw : typedFit (repeatedWordFactory hα G v hfit) t w)
    (hardWord : X → Fin p → Option Bool) (c : Fin (t^400*u)) (j : Fin 3)
    (h : (c,j)∉(factoryPhysicalOpen (repeatedWordFactory hα G v hfit) t w).1.val) :
    ∃ y : FactorySlots (repeatedWordFactory hα G v hfit) t,
      w.2.val.mate (factoryClauseSocket t c j)=Sum.inr y ∧
      wordTrialHard hα G v hfit t w hardWord
        (wordFactoryFormula (repeatedWordFactory hα G v hfit) t w c j).1 =
          hardWord (w.1.1 y.1) ((v (finProdFinEquiv.symm y.2)).1) := by
  obtain ⟨y,hy,hym⟩ := actualFactory_filled_port hα G v hfit t w hw c j h
  refine ⟨y,hy,?_⟩
  rw [hym]
  exact wordTrialHard_names hα G v hfit t w hardWord (y.1,(v (finProdFinEquiv.symm y.2)).1)

#print axioms wordTrialHard_filled
end Response.SATModel.EnergyBridge
