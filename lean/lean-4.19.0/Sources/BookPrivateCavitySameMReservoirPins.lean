module

public import BookPrivateCavitySameMReservoirCutCharacter
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators

variable {E K R : Type*} [DecidableEq E] [CommSemiring R]

def pinnedPartition (L : Finset E) (A : Finset K) (C : K→Finset E) (J : Finset E) (z : E→R) : R :=
  ∑ S∈L.powerset, if Compatible A C S ∧ J⊆S then ∏ e∈S,z e else 0

theorem pinnedPartition_empty (L : Finset E) (A : Finset K) (C : K→Finset E) (z : E→R) :
    pinnedPartition L A C ∅ z=partition L A C z := by
  simp [pinnedPartition,partition]

theorem insert_subset_reduce (J S : Finset E) (v : E) :
    J⊆insert v S ↔ J.erase v⊆S := by
  constructor
  · intro h x hx
    rcases Finset.mem_insert.mp (h (Finset.mem_of_mem_erase hx)) with e|hh
    · exact ((Finset.ne_of_mem_erase hx) e).elim
    · exact hh
  · intro h x hx
    by_cases he : x=v
    · subst x
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨he,hx⟩))

theorem pinnedPartition_pin (L : Finset E) (A : Finset K) (C : K→Finset E) (J : Finset E) (z : E→R)
    (v : E) (hv : v∈L) (hJ : v∈J) :
    pinnedPartition L A C J z=
      z v*pinnedPartition (L.erase v) A (oneConstraints C v) (J.erase v) z := by
  unfold pinnedPartition
  conv_lhs => rw [←Finset.insert_erase hv]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase v L),Finset.mul_sum]
  have hzero :
      (∑ S∈(L.erase v).powerset,if Compatible A C S ∧ J⊆S then ∏ e∈S,z e else 0)=0 := by
    apply Finset.sum_eq_zero
    intro S hS
    have hnot : ¬ J⊆S := fun h => Finset.notMem_erase v L ((Finset.mem_powerset.mp hS) (h hJ))
    simp [hnot]
  rw [hzero,zero_add]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hnot : v∉S := fun h => Finset.notMem_erase v L ((Finset.mem_powerset.mp hS) h)
  simp [compatible_one,insert_subset_reduce,Finset.prod_insert hnot,mul_ite]

theorem pinnedPartition_impossible (L : Finset E) (A : Finset K) (C : K→Finset E) (J : Finset E) (z : E→R)
    (h : ¬ J⊆L ∨ ¬ Compatible A C J) :
    pinnedPartition L A C J z=0 := by
  unfold pinnedPartition
  refine Finset.sum_eq_zero fun S hS => ?_
  have h' : ¬ (Compatible A C S ∧ J⊆S) := by
    intro he
    rcases h with h|h
    · exact h (he.2.trans (Finset.mem_powerset.mp hS))
    · apply h
      intro k hk hsub
      exact he.1 k hk (hsub.trans he.2)
  rw [ite_eq_right h']

theorem partition_add_constraint [DecidableEq K] (L : Finset E) (A : Finset K) (C : K→Finset E)
    (z : E→R) (k : K) :
    partition L A C z=
      partition L (insert k A) C z+pinnedPartition L A C (C k) z := by
  unfold partition pinnedPartition
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h : Compatible (insert k A) C S ↔ Compatible A C S ∧ ¬ C k⊆S := by
    unfold Compatible
    simp [and_comm]
  by_cases h₁ : Compatible A C S <;> by_cases h₂ : C k⊆S <;> simp [h,h₁,h₂]

end JSP960.BookPrivateCavity.SameM.Reservoir
