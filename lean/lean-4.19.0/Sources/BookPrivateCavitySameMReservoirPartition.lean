module

public import BookPrivateCavitySameMMaxCoupling
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators

variable {E K R : Type*} [DecidableEq E] [CommSemiring R]

def Compatible (A : Finset K) (C : K→Finset E) (S : Finset E) : Prop :=
  ∀ k∈A, ¬ C k ⊆ S

instance (A : Finset K) (C : K→Finset E) (S : Finset E) :
    Decidable (Compatible A C S) := by unfold Compatible; infer_instance

def zeroConstraints (A : Finset K) (C : K→Finset E) (v : E) : Finset K :=
  A.filter (fun k => v∉C k)

def oneConstraints (C : K→Finset E) (v : E) (k : K) : Finset E := (C k).erase v

def partition (L : Finset E) (A : Finset K) (C : K→Finset E) (z : E→R) : R :=
  ∑ S∈L.powerset, if Compatible A C S then ∏ e∈S,z e else 0

theorem compatible_zero (A : Finset K) (C : K→Finset E) (S : Finset E) (v : E) (hv : v∉S) :
    Compatible A C S ↔ Compatible (zeroConstraints A C v) C S := by
  constructor
  · intro h k hk
    exact h k (Finset.mem_filter.mp hk).1
  · intro h k hk hsub
    have hnot : v∉C k := fun hvC => hv (hsub hvC)
    exact h k (Finset.mem_filter.mpr ⟨hk,hnot⟩) hsub

theorem compatible_one (A : Finset K) (C : K→Finset E) (S : Finset E) (v : E) :
    Compatible A C (insert v S) ↔ Compatible A (oneConstraints C v) S := by
  have hSub (k : K) : C k ⊆ insert v S ↔ (C k).erase v ⊆ S := by
    constructor
    · intro h x hx
      rcases Finset.mem_insert.mp (h (Finset.mem_of_mem_erase hx)) with e|hx'
      · exact ((Finset.ne_of_mem_erase hx) e).elim
      · exact hx'
    · intro h x hx
      by_cases heq : x=v
      · subst x
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨heq,hx⟩))
  unfold Compatible oneConstraints
  simp_rw [hSub]

theorem partition_insert (L : Finset E) (A : Finset K) (C : K→Finset E) (z : E→R) (v : E)
    (hv : v∉L) :
    partition (insert v L) A C z=
      partition L (zeroConstraints A C v) C z+z v*partition L A (oneConstraints C v) z := by
  unfold partition
  rw [Finset.sum_powerset_insert hv,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hnot : v∉S := fun hm => hv ((Finset.mem_powerset.mp hS) hm)
    simp [compatible_zero A C S v hnot]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hnot : v∉S := fun hm => hv ((Finset.mem_powerset.mp hS) hm)
    simp [compatible_one,Finset.prod_insert hnot, mul_ite]

theorem partition_delete (L : Finset E) (A : Finset K) (C : K→Finset E) (z : E→R) (v : E)
    (hv : v∈L) :
    partition L A C z=
      partition (L.erase v) (zeroConstraints A C v) C z+
        z v*partition (L.erase v) A (oneConstraints C v) z := by
  conv_lhs => rw [←Finset.insert_erase hv]
  exact partition_insert _ A C z v (Finset.notMem_erase _ _)

def incidence (A : Finset K) (C : K→Finset E) (w : E) : ℕ :=
  (A.filter (fun k => w∈C k)).card

theorem incidence_zero_le (A : Finset K) (C : K→Finset E) (v w : E) :
    incidence (zeroConstraints A C v) C w ≤ incidence A C w := by
  apply Finset.card_le_card
  intro k hk
  have h := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h.1).1,h.2⟩

theorem incidence_one_le (A : Finset K) (C : K→Finset E) (v w : E) :
    incidence A (oneConstraints C v) w ≤ incidence A C w := by
  apply Finset.card_le_card
  intro k hk
  have h := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨h.1,Finset.mem_of_mem_erase h.2⟩

end JSP960.BookPrivateCavity.SameM.Reservoir
