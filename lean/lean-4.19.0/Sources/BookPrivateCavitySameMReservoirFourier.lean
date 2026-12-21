module

public import BookPrivateCavitySameMReservoirPartition
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators

variable {V X : Type*} [Fintype V] [DecidableEq V]

noncomputable def parityWalsh (T : Finset X) (boundary : X→Finset V)
    (w : X→ℝ) (s : V→Bool) : ℝ := ∑ x∈T,w x*colorChar (boundary x) s

theorem parity_fiber_inversion (T : Finset X) (boundary : X→Finset V) (w : X→ℝ) (p : Finset V) :
    (∑ s : V→Bool,colorChar p s*parityWalsh T boundary w s)/(Fintype.card (V→Bool):ℝ) =
      ∑ x∈T.filter (fun x => boundary x=p),w x := by
  have hpos : (0:ℝ)<Fintype.card (V→Bool) := by exact_mod_cast Fintype.card_pos
  apply (div_eq_iff hpos.ne').mpr
  unfold parityWalsh
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (x : X) : (∑ s : V→Bool,colorChar p s*(w x*colorChar (boundary x) s)) =
       w x*(if boundary x=p then (Fintype.card (V→Bool):ℝ) else 0) := by
    have hx (s : V→Bool) : colorChar p s*(w x*colorChar (boundary x) s)=
      w x*(colorChar (boundary x) s*colorChar p s) := by ring
    simp_rw [hx,←Finset.mul_sum,colorChar_sum_cross]
  simp_rw [h,Finset.sum_filter,Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by
    by_cases hx : boundary x=p <;> simp [hx]

noncomputable def paritySizePartition {K : Type*} (L : Finset X) (A : Finset K)
    (C : K→Finset X) (size : ℕ) (boundary : Finset X→Finset V) (p : Finset V) (z : X→ℝ)
    [DecidableEq X] : ℝ :=
  ∑ S∈L.powerset.filter (fun S => Compatible A C S ∧ S.card=size ∧ boundary S=p), ∏ x∈S,z x

theorem paritySizePartition_fourier {K : Type*} [DecidableEq X] (L : Finset X) (A : Finset K)
    (C : K→Finset X) (size : ℕ) (boundary : Finset X→Finset V) (p : Finset V) (z : X→ℝ) :
    paritySizePartition L A C size boundary p z =
    (∑ s : V→Bool, colorChar p s *
       parityWalsh (L.powerset.filter (fun S => Compatible A C S ∧ S.card=size))
         boundary (fun S => ∏ x∈S,z x) s)/(Fintype.card (V→Bool):ℝ) := by
  rw [parity_fiber_inversion]
  unfold paritySizePartition
  congr 1
  ext S
  simp [and_assoc]

end JSP960.BookPrivateCavity.SameM.Reservoir
