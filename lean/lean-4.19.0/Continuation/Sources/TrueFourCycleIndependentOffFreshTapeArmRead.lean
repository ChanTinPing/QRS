module

public import TrueFourCycleIndependentOffFreshLiteralWalkLists
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- For an ordered split at length l, the right arm is read
outwards, i.e. in reverse traversal direction; the terminal
endpoint y is its initial focus and not an additional birth. -/
def offFreshTapeOrderedArms {I : Type*} (x : I) (l : ℕ) (xs : List I) : List I×List I :=
  (xs.take l,(((x::xs).drop l).reverse).drop 1)

theorem off_fresh_tape_arms_reconstruct {I : Type*} (x y : I) (l : ℕ) (xs : List I)
    (hLast : (x::xs).getLast?=some y) (hl : l<(x::xs).length) :
    let U := offFreshTapeOrderedArms x l xs
    (x::xs)=(x::U.1).take l++U.2.reverse++[y] := by
  intro U
  obtain ⟨Z,hZ⟩ := List.getLast?_eq_some_iff.mp hLast
  have hlZ : l≤Z.length := by
    rw [hZ,List.length_append,List.length_singleton] at hl
    omega
  have hD : (x::xs).drop l=Z.drop l++[y] := by
    rw [hZ,List.drop_append_eq_append_drop,Nat.sub_eq_zero_of_le hlZ,List.drop_zero]
  have hRight : U.2.reverse=Z.drop l := by
    change ((((x::xs).drop l).reverse).drop 1).reverse=Z.drop l
    rw [hD,List.reverse_append]
    simp
  have hLeft : (x::U.1).take l=(x::xs).take l := by
    change (x::xs.take l).take l=(x::xs).take l
    cases l with
    | zero => rfl
    | succ l =>
      simp only [List.take_succ_cons,List.take_take, Nat.min_eq_left (Nat.le_succ l)]
  rw [hRight,hLeft,List.append_assoc,←hD,List.take_append_drop]

theorem off_fresh_tape_arms_fixed_end_injective {I : Type*}
    (x y : I) (l : ℕ) (xs ys : List I)
    (hLast₁ : (x::xs).getLast?=some y) (hLast₂ : (x::ys).getLast?=some y)
    (hL₁ : l<(x::xs).length) (hL₂ : l<(x::ys).length)
    (hRead : offFreshTapeOrderedArms x l xs=offFreshTapeOrderedArms x l ys) :
    xs=ys := by
  have hEq : x::xs=x::ys := by
    rw [off_fresh_tape_arms_reconstruct x y l xs hLast₁ hL₁,
      off_fresh_tape_arms_reconstruct x y l ys hLast₂ hL₂,hRead]
  exact (List.cons.inj hEq).2

#print axioms off_fresh_tape_arms_reconstruct
#print axioms off_fresh_tape_arms_fixed_end_injective
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
