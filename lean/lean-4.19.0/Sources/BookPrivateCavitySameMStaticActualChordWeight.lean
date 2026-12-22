module

public import BookPrivateCavitySameMStaticFarCover
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def exteriorWitnessRoster (A : V→V→Bool) (u v x y : V) : Finset V :=
  Finset.univ.filter fun z=>z≠u ∧ z≠v ∧ z≠x ∧ z≠y ∧ A x z=true ∧ A y z=true

theorem exterior_codegree_card (A : V→V→Bool) (u v x y : V) :
    exteriorCodegree (edgeWeight A) u v x y=(exteriorWitnessRoster A u v x y).card := by
  have hcard : (∑ _∈exteriorWitnessRoster A u v x y,(1:ℝ))=(exteriorWitnessRoster A u v x y).card := by simp
  rw [←hcard]
  unfold exteriorCodegree exteriorWitnessRoster
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : z≠u ∧ z≠v ∧ z≠x ∧ z≠y
  · cases hx : A x z <;> cases hy : A y z <;> simp [h,edgeWeight,hx,hy]
  · have h' : ¬(z≠u ∧ z≠v ∧ z≠x ∧ z≠y ∧ A x z=true ∧ A y z=true) := by
      intro hh
      exact h ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1⟩
    rw [ite_eq_right h,ite_eq_right h']

omit [DecidableEq V] in
theorem xorWalk_is_plainWalk (A : V→V→Bool) (u v : V) {k : ℕ} {x : V} {w : List V}
    (h : IsHostWalkFrom (xorNeighborhood A u v) k x w) :
    IsHostWalkFrom (fullNeighbors A) k x w := by
  induction h with
  | zero => exact .zero _
  | next h₁ _ ih =>
    apply IsHostWalkFrom.next _ ih
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(xor_neighborhood_mem A u v _ _).mp h₁ |>.2.2⟩

theorem exteriorWitness_in_chord (A : V→V→Bool) (u v x y : V) (k : ℕ) (w : List V)
    (hSym : ∀ a b,A a b=A b a)
    (hW : IsHostWalkFrom (xorNeighborhood A u v) k x w) (hLast : w.getLast?=some y)
    (z : V) (hz : z∈exteriorWitnessRoster A u v x y) :
    (w,z)∈closedChordWitness (fullNeighbors A) k x := by
  obtain ⟨_,_,_,_,hx,hy⟩ := (Finset.mem_filter.mp hz).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨(fixedStartHostWalk_spec _ _ _ _).mpr (xorWalk_is_plainWalk A u v hW),Finset.mem_univ _⟩,
    ⟨y,hLast,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hSym x z) ▸ hx⟩⟩⟩

end JSP960.BookPrivateCavity.SameM
