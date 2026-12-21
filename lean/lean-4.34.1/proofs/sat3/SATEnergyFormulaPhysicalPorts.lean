module

public import SATEnergyFactoryRootRepair
public import SATEnergyFactoryRepeatBill
public import SATEnergyMacroSocketQueue
@[expose] public section

/-! Identify every filled literal of the original formula with its actual physical
mate, not with an artificial completion. Its sign and owner are the macro inventory. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge

variable {α : ℝ} {A X D : Type} [Fintype A] [Nonempty A] [Fintype X] [Fintype D]
variable {u p : ℕ} [NeZero u] (hα : 0<α)
variable (G : Garden A X D (u*3)) (v : Inventory p u) (hfit : (p:ℝ)*α≤u)
variable (t : ℕ)

abbrev repeatedPhysical (hα : 0<α) (G : Garden A X D (u*3)) (v : Inventory p u)
    (hfit : (p:ℝ)*α≤u) (t : ℕ) :=
  FactoryPhysical (repeatedWordFactory hα G v hfit) t

def factoryClauseSocket (c : Fin (t^400*u)) (j : Fin 3) : MacroSocket (t^400) u :=
  Sum.inl ((layout3 (t^400) u).symm (c,j))

def factoryClauseOwner (c : Fin (t^400*u)) : MacroOwner (t^400) u p :=
  ((finProdFinEquiv.symm c).1,Sum.inl (finProdFinEquiv.symm c).2)

omit [NeZero u] in
theorem factoryClauseSocket_owner (c : Fin (t^400*u)) (j : Fin 3) :
    macroOwnerOf v (factoryClauseSocket t c j)=factoryClauseOwner t c := by
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective c
  have h : (layout3 (t^400) u).symm (finProdFinEquiv (i,k),j) =
      (i,finProdFinEquiv (k,j)) := by rw [← layout3_apply,Equiv.symm_apply_apply]
  simp only [factoryClauseSocket,h,macroOwnerOf,factoryClauseOwner,Equiv.symm_apply_apply]

set_option maxHeartbeats 1300000 in
theorem actualFactory_filled_port
    (w : repeatedPhysical hα G v hfit t) (hw : typedFit (repeatedWordFactory hα G v hfit) t w)
    (c : Fin (t^400*u)) (j : Fin 3)
    (h : (c,j)∉(factoryPhysicalOpen (repeatedWordFactory hα G v hfit) t w).1.val) :
    ∃ y : FactorySlots (repeatedWordFactory hα G v hfit) t,
      w.2.val.mate (factoryClauseSocket t c j)=Sum.inr y ∧
      wordFactoryFormula (repeatedWordFactory hα G v hfit) t w c j =
        (macroNames (repeat_fits_population hα p u t hfit) (y.1,(v (finProdFinEquiv.symm y.2)).1),
          (v (finProdFinEquiv.symm y.2)).2) := by
  let F := repeatedWordFactory hα G v hfit
  let rename := layout3 (t^400) u
  let _ := Garden.sample_graph (b:=u*3) t
  let l := book (n:=t^400) G.left
  let r := book (n:=t^400) G.right
  let P := physicalBaseGraph l r (h:=t^300) w
  let e : Completions (moveGraph rename P) := factoryChosenCompletion F t w
  let s := rename.symm (c,j)
  let y := rename.symm (e.val (c,j))
  have hs : s∉P.1.val := by
    intro hm
    apply h
    change (c,j)∈P.1.val.map rename.toEmbedding
    exact mem_map.mpr ⟨s,hm,rename.apply_symm_apply _⟩
  have hm := displayed_completion_mate rename (l w.1.1) (r w.1.1) w.2.val P
    (factoryPhysical_fitted F t w hw) e s hs
  rw [show rename s=(c,j) from rename.apply_symm_apply _] at hm
  refine ⟨y,hm,?_⟩
  change repeatedInventory (repeat_fits_population hα p u t hfit) v (e.val (c,j))=_
  rw [← show rename y=e.val (c,j) from rename.apply_symm_apply _]
  exact repeatedInventory_layout3 (repeat_fits_population hα p u t hfit) v y.1 y.2

#print axioms factoryClauseSocket_owner
#print axioms actualFactory_filled_port
end Response.SATModel.EnergyBridge
