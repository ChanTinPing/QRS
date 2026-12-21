module

public import SATEnergyFiniteClauseInventory
public import SATEnergyFactoryRootRepair
public import SATEnergyFactoryRepeatBill
@[expose] public section

/-!
# The finite factory's clock window has bounded physical inventory

A visible occurrence maps injectively into its real right socket.
Thus the inventory bound on each variable is also a bound on the
incident active clauses read by the common capped program, uniform in
factory multiplicity.
-/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

variable {α : ℝ} (F : PaperFactory α) (t : ℕ) (w : FactoryPhysical F t)
variable (hard : Fin (PhysicalN F t) → Option Bool)
variable (row : Fin (PhysicalN F t) → ℕ → Option Bool × Bool)
variable (fallback : Assignment (PhysicalN F t))

def factoryClockIncidence (v : Fin (PhysicalN F t)) : Finset (Fin (PhysicalM F t)) :=
  let W := factoryWithClock F t w hard row fallback
  ((Finset.univ : Finset (Ports (PhysicalM F t))).filter
    (fun s => W.active s.1 ∧ (W.port s.1 s.2).1=v)).image Prod.fst

theorem factoryClockIncidence_exact (v : Fin (PhysicalN F t)) (c : Fin (PhysicalM F t)) :
    c∈factoryClockIncidence F t w hard row fallback v ↔
      (factoryWithClock F t w hard row fallback).active c ∧ ∃ j : Fin 3,
        ((factoryWithClock F t w hard row fallback).port c j).1=v := by
  unfold factoryClockIncidence
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨d,j⟩,h,rfl⟩
    have hv := (Finset.mem_filter.mp h).2
    exact ⟨hv.1,j,hv.2⟩
  · rintro ⟨h,j,hj⟩
    exact ⟨(c,j),Finset.mem_filter.mpr ⟨mem_univ _,h,hj⟩,rfl⟩

theorem factoryClockIncidence_card (D : ℕ) (hD : boundedFactoryInventory F D)
    (v : Fin (PhysicalN F t)) :
    (factoryClockIncidence F t w hard row fallback v).card≤D := by
  unfold factoryClockIncidence
  let e := factoryChosenCompletion F t w
  let i := physicalInventory F t w
  have h := hD t (factoryPhysicalTag F t w) v
  change (Finset.univ.filter fun s => (i s).1=v).card≤D at h
  refine Finset.card_image_le.trans ((Finset.card_le_card_of_injOn e.val ?_ e.val.injective.injOn).trans h)
  intro s hs
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.2⟩

theorem factoryFiniteClockBall_card (D : ℕ) (hD : boundedFactoryInventory F D)
    (v : Fin (PhysicalN F t)) (R : ℕ) :
    ((factoryWithClock F t w hard row fallback).finiteClauseBall
      (factoryClockIncidence F t w hard row fallback) v R).card≤D*(1+3*D)^R :=
  (factoryWithClock F t w hard row fallback).finiteClauseBall_card D
    (factoryClockIncidence_card F t w hard row fallback D hD) v R

#print axioms factoryClockIncidence_card
#print axioms factoryFiniteClockBall_card
end Response.SATModel.EnergyBridge
