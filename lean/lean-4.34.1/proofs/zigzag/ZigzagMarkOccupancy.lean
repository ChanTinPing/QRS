module

public import ZigzagLocalMarkWindow
public import Mathlib.Data.Finset.Card
@[expose] public section

/-! The actual vertex counts entering the two-vertex-field calculation.
A shared top class is counted once in the union of the two placements. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X : Type*} [DecidableEq X] [Fintype X]

def topVertices (P : Finset (Finset X)) : Finset X := P.biUnion id

def vertexOccupancy (P : Finset (Finset X)) (v : X) : ℕ := (P.filter (fun D => v ∈ D)).card

omit [Fintype X] in
theorem topVertices_card_of_disjoint {P : Finset (Finset X)} {b : ℕ}
    (dis : (P : Set (Finset X)).PairwiseDisjoint id) (size : ∀ D ∈ P, D.card = b) :
    (topVertices P).card = b*P.card := by
  unfold topVertices
  rw [card_biUnion dis]
  change (∑ D ∈ P, D.card) = _
  rw [sum_congr rfl size,sum_const,Nat.nsmul_eq_mul,mul_comm]

omit [Fintype X] in
private theorem occupancy_of_disjoint {P : Finset (Finset X)}
    (dis : (P : Set (Finset X)).PairwiseDisjoint id) (v : X) :
    vertexOccupancy P v = if v ∈ topVertices P then 1 else 0 := by
  by_cases hv : v ∈ topVertices P
  · obtain ⟨D,hD,hd⟩ := mem_biUnion.mp hv
    have eq : P.filter (fun A => v ∈ A) = {D} := by
      ext A
      simp only [mem_filter,mem_singleton]
      constructor
      · rintro ⟨hA,ha⟩
        by_contra hn
        exact disjoint_left.mp (dis hA hD hn) ha hd
      · rintro rfl
        exact ⟨hD,hd⟩
    rw [vertexOccupancy,eq,card_singleton,ite_eq_left hv]
  · have eq : P.filter (fun A => v ∈ A) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      exact hv (mem_biUnion.mpr ⟨A,(mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
    rw [vertexOccupancy,eq,card_empty,ite_eq_right hv]

private theorem occupancy_sum (P : Finset (Finset X)) {b : ℕ} (size : ∀ D ∈ P, D.card = b) :
    ∑ v, vertexOccupancy P v = b*P.card := by
  have f (v : X) : vertexOccupancy P v = ∑ D ∈ P, if v ∈ D then 1 else 0 := by
    rw [vertexOccupancy,← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]
  simp_rw [f]
  rw [sum_comm]
  have t (D : Finset X) (hD : D ∈ P) : (∑ v, if v ∈ D then (1:ℕ) else 0) = b := by
    rw [← sum_filter,show (univ : Finset X).filter (fun v => v ∈ D) = D by ext v; simp,
      sum_const,Nat.nsmul_eq_mul,mul_one,size D hD]
  rw [sum_congr rfl t,sum_const,Nat.nsmul_eq_mul,mul_comm]

omit [Fintype X] in
theorem occupancy_union_bound {P Q : Finset (Finset X)}
    (hp : (P : Set (Finset X)).PairwiseDisjoint id) (hq : (Q : Set (Finset X)).PairwiseDisjoint id) (v : X) :
    vertexOccupancy (P ∪ Q) v ≤ 2 := by
  have h := card_union_add_card_inter (P.filter (fun A => v ∈ A)) (Q.filter (fun A => v ∈ A))
  change (P.filter _ ∪ Q.filter _).card + (P.filter _ ∩ Q.filter _).card =
    vertexOccupancy P v+vertexOccupancy Q v at h
  rw [← filter_union,← filter_inter_distrib] at h
  change vertexOccupancy (P ∪ Q) v+vertexOccupancy (P ∩ Q) v = _ at h
  rw [occupancy_of_disjoint hp,occupancy_of_disjoint hq] at h
  split_ifs at h <;> omega

theorem occupancy_union_sums {P Q : Finset (Finset X)} {b : ℕ}
    (hp : (P : Set (Finset X)).PairwiseDisjoint id) (hq : (Q : Set (Finset X)).PairwiseDisjoint id)
    (size : ∀ D ∈ P ∪ Q, D.card = b) :
    (∑ v, vertexOccupancy (P ∪ Q) v) = b*(P ∪ Q).card ∧
    (∑ v, (vertexOccupancy (P ∪ Q) v)^2) = b*(P ∪ Q).card +
      2*((topVertices P ∩ topVertices Q).card - b*(P ∩ Q).card) := by
  have common : ((P ∩ Q : Finset (Finset X)): Set (Finset X)).PairwiseDisjoint id :=
    fun _ h _ h' ne => hp (mem_inter.mp h).1 (mem_inter.mp h').1 ne
  have hsub : topVertices (P ∩ Q) ⊆ topVertices P ∩ topVertices Q := by
    intro v hv
    obtain ⟨D,hD,hd⟩ := mem_biUnion.mp hv
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨D,(mem_inter.mp hD).1,hd⟩,mem_biUnion.mpr ⟨D,(mem_inter.mp hD).2,hd⟩⟩
  have hcard : (topVertices (P ∩ Q)).card = b*(P ∩ Q).card := by
    exact topVertices_card_of_disjoint common (fun D hD => size D (mem_union_left _ (mem_inter.mp hD).1))
  let D := (topVertices P ∩ topVertices Q) \ topVertices (P ∩ Q)
  have point (v : X) : (vertexOccupancy (P ∪ Q) v)^2 = vertexOccupancy (P ∪ Q) v + (if v ∈ D then 2 else 0) := by
    have eq := card_union_add_card_inter (P.filter (fun A => v ∈ A)) (Q.filter (fun A => v ∈ A))
    change (P.filter _ ∪ Q.filter _).card + (P.filter _ ∩ Q.filter _).card =
      vertexOccupancy P v+vertexOccupancy Q v at eq
    rw [← filter_union,← filter_inter_distrib] at eq
    change vertexOccupancy (P ∪ Q) v+vertexOccupancy (P ∩ Q) v = _ at eq
    rw [occupancy_of_disjoint hp,occupancy_of_disjoint hq,occupancy_of_disjoint common] at eq
    have sub : v ∈ topVertices (P ∩ Q) → v ∈ topVertices P ∧ v ∈ topVertices Q := fun hv => mem_inter.mp (hsub hv)
    simp only [D,mem_sdiff,mem_inter]
    have h := occupancy_union_bound hp hq v
    have poss : vertexOccupancy (P ∪ Q) v = 0 ∨ vertexOccupancy (P ∪ Q) v = 1 ∨ vertexOccupancy (P ∪ Q) v = 2 := by omega
    rcases poss with h₀|h₀|h₀ <;> rw [h₀] at eq ⊢ <;> norm_num at eq ⊢
    all_goals split_ifs at eq ⊢ <;> tauto
  refine ⟨occupancy_sum _ size, ?_⟩
  simp_rw [point]
  rw [sum_add_distrib,occupancy_sum _ size,← sum_filter,
    show (univ : Finset X).filter (fun v => v ∈ D) = D by ext v; simp,sum_const,Nat.nsmul_eq_mul,mul_comm D.card]
  unfold D
  rw [card_sdiff_of_subset hsub,hcard]

end Response.Zigzag.Replica.FibreRepair
