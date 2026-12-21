module

public import SATReverseSocketTower
@[expose] public section

noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {m n k : ℕ}

theorem oddMasked_base {a : Socket m n} (x y : SocketBit m n → BareShape k)
    (ho : ∀ j,j.1≠a→x j=y j) :
    oddMasked k 0 [slotTag a] (assemble x) (assemble y) := by
  let f : SocketBit m n → BareShape 0 := fun _=>()
  let u : ∀ j,ShapeLeaves 0 (f j)→BareShape k := fun j _=>x j
  let w : ∀ j,ShapeLeaves 0 (f j)→BareShape k := fun j _=>y j
  refine ⟨assemble f,socketLabels f u,socketLabels f w,?_,?_,?_⟩
  · rw [socketLabels_interchange]; rfl
  · rw [socketLabels_interchange]; rfl
  · rintro ⟨⟨e,i,c⟩,l⟩ hl
    have h (j : SocketBit m n) (ht : [slotTag j.1]≠[slotTag a]) : x j=y j :=
      ho j (fun hj=>ht (by rw [hj]))
    cases e <;> cases c
    · exact h (⟨false,i⟩,false) hl
    · exact h (⟨false,i⟩,true) hl
    · exact h (⟨true,i⟩,false) hl
    · exact h (⟨true,i⟩,true) hl

#print axioms oddMasked_base
end Response.SATModel.ReverseReport
