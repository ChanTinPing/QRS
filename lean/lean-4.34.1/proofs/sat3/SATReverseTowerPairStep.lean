module

public import SATReverseSocketTower
@[expose] public section

/-! A two-step lift carries the same exceptional addresses upwards.
The old variables' slot need not exist in any off-path sibling. -/
noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {m n : ℕ}

theorem oddMasked_step {k d : ℕ} {v : List RouteDigit} {a : Socket m n} {b : Bool}
    (x y : SocketBit m n → BareShape (k+(d+1)))
    (h : oddMasked k d v (x (a,b)) (y (a,b))) (ho : ∀ j,j≠(a,b)→x j=y j) :
    oddMasked k (d+1) (slotTag a::pairSide b::v) (assemble x) (assemble y) := by
  have hh (j : SocketBit m n) :
      ∃ (s : BareShape (d+1)) (u w : ShapeLeaves (d+1) s → BareShape k),
        x j=cutBareShape k (d+1) s u ∧ y j=cutBareShape k (d+1) s w ∧
          ∀ l, slotTag j.1::pairSide j.2::oddAddress d s ((oddLeafPair d s).symm l).1 ≠ slotTag a::pairSide b::v → u l=w l := by
    by_cases hj : j=(a,b)
    · subst j
      obtain ⟨s,u,w,he,hf,hg⟩:=h
      exact ⟨s,u,w,he,hf,fun l hl=>hg l (fun eq=>hl (by rw [eq]))⟩
    · rw [ho j hj]
      exact ⟨_,_,_,(strip_rebuild k (d+1) (y j)).symm,(strip_rebuild k (d+1) (y j)).symm,fun _ _=>rfl⟩
  choose f u w hx hy he using hh
  refine ⟨assemble f,socketLabels f u,socketLabels f w,?_,?_,?_⟩
  · rw [socketLabels_interchange]
    exact congrArg assemble (funext hx)
  · rw [socketLabels_interchange]
    exact congrArg assemble (funext hy)
  · rintro ⟨⟨e,i,c⟩,l⟩ hl
    cases e <;> cases c
    · exact he (⟨false,i⟩,false) l hl
    · exact he (⟨false,i⟩,true) l hl
    · exact he (⟨true,i⟩,false) l hl
    · exact he (⟨true,i⟩,true) l hl

#print axioms oddMasked_step
end Response.SATModel.ReverseReport
