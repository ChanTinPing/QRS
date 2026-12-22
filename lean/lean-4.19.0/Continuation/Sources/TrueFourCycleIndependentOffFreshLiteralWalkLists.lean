module

public import TrueFourCycleIndependentOffFreshDeepRelativeFixedHorizon
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators Matrix
noncomputable section

/-- One reached neighbor label per link step, with no initial
vertex in this list. -/
def offFreshTapeReached {I : Type*} : (m : ℕ) → OffFreshWalkCode I m → List I
  | 0,_=>[]
  | m+1,w=>w.1::offFreshTapeReached m w.2

theorem off_fresh_tape_reached_length {I : Type*} (m : ℕ) :
    ∀ w : OffFreshWalkCode I m, (offFreshTapeReached m w).length=m := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro w
    change (w.1::offFreshTapeReached m w.2).length=m+1
    rw [List.length_cons,ih]

theorem off_fresh_tape_reached_injective {I : Type*} (m : ℕ) :
    Function.Injective (offFreshTapeReached (I:=I) m) := by
  induction m with
  | zero => intro p q _; cases p; cases q; rfl
  | succ m ih =>
    intro p q h
    change p.1::offFreshTapeReached m p.2=q.1::offFreshTapeReached m q.2 at h
    exact Prod.ext (List.cons.inj h).1 (ih (List.cons.inj h).2)

theorem off_fresh_tape_last_of_reached {I : Type*} (m : ℕ) :
    ∀ (x : I) (w : OffFreshWalkCode I m),
      offFreshWalkTapeLast m x w=(offFreshTapeReached m w).getLast?.getD x := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro x w
    change offFreshWalkTapeLast m w.1 w.2=((w.1::offFreshTapeReached m w.2).getLast?).getD x
    rw [ih]
    cases m with
    | zero => rfl
    | succ m => simp [offFreshTapeReached,List.getLast?]

theorem off_fresh_tape_closed_endpoints {I : Type*} (A : I→I→Prop) (m : ℕ) :
    ∀ (x y : I) (w : OffFreshWalkCode I m),
      offFreshWalkClosedOK A m x w y →
      (x::offFreshTapeReached m w).IsChain A ∧ offFreshWalkTapeLast m x w=y := by
  induction m with
  | zero =>
    intro x y w h
    change [x].IsChain A ∧ x=y
    exact ⟨by simp,h⟩
  | succ m ih =>
    intro x y w h
    obtain ⟨hxy,hTail⟩ := h
    obtain ⟨hChain,hEnd⟩ := ih w.1 y w.2 hTail
    exact ⟨List.isChain_cons_cons.mpr ⟨hxy,hChain⟩,hEnd⟩

#print axioms off_fresh_tape_reached_injective
#print axioms off_fresh_tape_closed_endpoints
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
