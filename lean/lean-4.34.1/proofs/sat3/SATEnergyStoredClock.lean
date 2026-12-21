module

public import SATEnergyClockViewEmbedding
public import SATEnergyFiniteClauseInventory
@[expose] public section

/-!
# Stored clauses give a faithful finite typed clock input

The finite marked window is a real clock input, not a promise that a
rule happens to be local. It uses the physical port labels and one
shared assignment, on the variable names actually carried by the
record plus the supplied finite query roots.
-/
noncomputable section
open scoped Classical
open Finset
namespace Response.SATModel.EnergyBridge.RepairClockInput

variable {V C : Type} (W : RepairClockInput V C)

def storedVars (Q : Finset C) (extra : Finset V) : Finset V :=
  extra ∪ Q.biUnion (fun c => (Finset.univ : Finset (Fin 3)).image (fun j => (W.port c j).1))

theorem port_in_storedVars (Q : Finset C) (extra : Finset V) {c : C} (h : c∈Q) (j : Fin 3) :
    (W.port c j).1 ∈ W.storedVars Q extra :=
  mem_union_right _ (mem_biUnion.mpr ⟨c,h,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩)

def storedClock (Q : Finset C) (extra : Finset V) :
    RepairClockInput {v // v∈W.storedVars Q extra} {c // c∈Q} where
  port c j := (⟨(W.port c.val j).1,W.port_in_storedVars Q extra c.property j⟩,(W.port c.val j).2)
  active c := W.active c.val
  hard v := W.hard v.val
  row v := W.row v.val
  fallback v := W.fallback v.val

def storedClockView (Q : Finset C) (extra : Finset V) :
    View (W.storedClock Q extra) (W.restricted (Q : Set C)) where
  vars := ⟨Subtype.val,Subtype.val_injective⟩
  clauses := ⟨Subtype.val,Subtype.val_injective⟩
  ports _ _ := rfl
  active c := and_iff_left c.property
  covers c h := ⟨⟨c,h.2⟩,rfl⟩
  hard _ := rfl
  row _ _ := rfl
  fallback _ := rfl

theorem assign_from_stored_radius (atV : V → Finset C)
    (hAt : ∀ v c,c∈atV v ↔ W.active c ∧ ∃ j : Fin 3,(W.port c j).1=v)
    (v : V) (caps : List ℕ) :
    let Q := W.finiteClauseBall atV v caps.sum
    W.assign caps v = (W.storedClock Q {v}).assign caps
      ⟨v,mem_union_left _ (Finset.mem_singleton_self v)⟩ := by
  dsimp only
  let Q := W.finiteClauseBall atV v caps.sum
  have hQ : (Q : Set C)=W.clauseBall v caps.sum := by
    ext c
    exact W.finiteClauseBall_exact hAt v caps.sum c
  let z : {v' // v'∈W.storedVars Q {v}} := ⟨v,mem_union_left _ (Finset.mem_singleton_self v)⟩
  have h := (W.storedClockView Q {v}).assign_eq caps z
  change (W.restricted (Q : Set C)).assign caps v = (W.storedClock Q {v}).assign caps z at h
  have hR := W.assign_capped_radius v caps
  rw [← hQ] at hR
  exact hR.trans h

#print axioms assign_from_stored_radius
end Response.SATModel.EnergyBridge.RepairClockInput
