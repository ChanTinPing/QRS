module

public import SATEnergyFactoryClockInventory
@[expose] public section

/-!
# The factory's literal port owner can be decoded in one macro

For a repeated finite word table, a socket's right owner is exactly
the copy number and the local variable of the fixed inventory.
Thus its ordered variable word and corresponding child ports are
readable from the (whole macro, local position) mark. Access to
unrevealed other macros is not required to decode the next colour.
-/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge

variable {α : ℝ} {A X D : Type} [Fintype A] [Nonempty A] [Fintype X] [Fintype D]

def repeatedWordFactory (hα : 0<α) {u p : ℕ} [NeZero u]
    (G : Garden A X D (u*3)) (v : Inventory p u) (hfit : (p:ℝ)*α≤u) : PaperFactory α where
  A := A
  X := X
  D := D
  u := u
  sampler := G
  assign t _ := repeatedInventory (repeat_fits_population hα p u t hfit) v

theorem repeatedWordFactory_assign (hα : 0<α) {u p : ℕ} [NeZero u]
    (G : Garden A X D (u*3)) (v : Inventory p u) (hfit : (p:ℝ)*α≤u)
    (t : ℕ) (x : (repeatedWordFactory hα G v hfit).Tag t) :
    (repeatedWordFactory hα G v hfit).assign t x =
      repeatedInventory (repeat_fits_population hα p u t hfit) v := rfl

theorem macroPorts_apply {n u : ℕ} (i : Fin n) (j : Fin u) (k : Fin 3) :
    macroPorts n u (i,(j,k)) = (finProdFinEquiv (i,j),k) := by
  simp [macroPorts]

theorem repeatedInventory_layout3 {n p N u : ℕ} (hn : n*p≤N)
    (v : Inventory p u) (i : Fin n) (s : Fin (u*3)) :
    repeatedInventory hn v (layout3 n u (i,s)) =
      (macroNames hn (i,(v (finProdFinEquiv.symm s)).1),(v (finProdFinEquiv.symm s)).2) := by
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective s
  rw [layout3_apply,Equiv.symm_apply_apply,← macroPorts_apply]
  unfold repeatedInventory
  rw [Equiv.symm_apply_apply]
  rfl

theorem actualRightOwner_eq_macro {u p : ℕ} [NeZero u] (hα : 0<α)
    (G : Garden A X D (u*3)) (v : Inventory p u) (hfit : (p:ℝ)*α≤u)
    (t : ℕ) (w : FactoryPhysical (repeatedWordFactory hα G v hfit) t)
    (x y : Slot (t^400) (u*3)) :
    (physicalInventory (repeatedWordFactory hα G v hfit) t w (layout3 (t^400) u x)).1 =
       (physicalInventory (repeatedWordFactory hα G v hfit) t w (layout3 (t^400) u y)).1 ↔
    x.1=y.1 ∧ (v (finProdFinEquiv.symm x.2)).1=(v (finProdFinEquiv.symm y.2)).1 := by
  let hN := repeat_fits_population hα p u t hfit
  change (repeatedInventory hN v (layout3 (t^400) u x)).1 =
    (repeatedInventory hN v (layout3 (t^400) u y)).1 ↔ _
  rcases x with ⟨i,s⟩
  rcases y with ⟨j,r⟩
  rw [repeatedInventory_layout3,repeatedInventory_layout3]
  exact (macroNames hN).injective.eq_iff.trans Prod.ext_iff

theorem actualRightLiteralSign_eq_macro {u p : ℕ} [NeZero u] (hα : 0<α)
    (G : Garden A X D (u*3)) (v : Inventory p u) (hfit : (p:ℝ)*α≤u)
    (t : ℕ) (w : FactoryPhysical (repeatedWordFactory hα G v hfit) t)
    (x : Slot (t^400) (u*3)) :
    (physicalInventory (repeatedWordFactory hα G v hfit) t w (layout3 (t^400) u x)).2 =
      (v (finProdFinEquiv.symm x.2)).2 := by
  let hN := repeat_fits_population hα p u t hfit
  change (repeatedInventory hN v (layout3 (t^400) u x)).2 = _
  rcases x with ⟨i,s⟩
  rw [repeatedInventory_layout3]

#print axioms actualRightOwner_eq_macro
#print axioms actualRightLiteralSign_eq_macro
end Response.SATModel.EnergyBridge
