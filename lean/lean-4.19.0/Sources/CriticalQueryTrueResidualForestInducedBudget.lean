module

public import CriticalQueryTrueResidualForestInducedCount
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
universe u
variable {X : Type u} [DecidableEq X]

/-- Literal adaptive obstruction budget for the entire homomorphism sample.
The denominator is the actual number of hom maps, and future sibling
visits see all previously selected child labels. -/
theorem forest_induced_bad_budget (H : Finset X) (G : SimpleGraph X) (b N : ℕ)
    (ε : ℝ)
    (hFirst : ∀ c s, (ForestShape.cons c s).maxWidth≤b → ∀ p S,p.elim True (fun x=>x∈H) → S.card≤N →
      forestFirstBadCount H G c s p S ≤
        (N:ℝ)*ε*((forestLabelings H G (.cons c s) p).card:ℝ))
    (t : ForestShape) (ht : t.maxWidth≤b) (p : Option X) (S : Finset X) (hp : p.elim True (fun x=>x∈H)) (hS : S.card+t.mass≤N) :
    forestBadCount H G t p S ≤ (t.mass:ℝ)*(N:ℝ)*ε*((forestLabelings H G t p).card:ℝ) := by
  classical
  induction t generalizing p S with
  | nil =>
    simp [forestBadCount,ForestShape.mass]
    intro x _
    simp [forestBad]
  | cons c s hc hs =>
    have hcB : c.maxWidth≤b :=
      ((le_max_left c.maxWidth s.maxWidth).trans (le_max_right _ _)).trans ht
    have hsB : s.maxWidth≤b :=
      ((le_max_right c.maxWidth s.maxWidth).trans (le_max_right _ _)).trans ht
    let F := forestAllowed H G p
    let Ls := forestLabelings H G s p
    let Lc := fun x=>forestLabelings H G c (some x)
    let Z := ((forestLabelings H G (.cons c s) p).card:ℝ)
    have hZ : Z = ∑ x ∈ F,((Lc x).card:ℝ)*(Ls.card:ℝ) := by
      unfold Z
      rw [forest_labelings_card_rec]
      simp only [Nat.cast_sum,Nat.cast_mul]
      rfl
    have hr := hFirst c s ht p S hp (show S.card≤N by omega)
    have hc1 : (∑ x ∈ F,forestBadCount H G c (some x) (insert x S)*(Ls.card:ℝ)) ≤
        (c.mass:ℝ)*(N:ℝ)*ε*Z := by
      rw [hZ,mul_sum]
      apply sum_le_sum
      intro x hx
      have hh : (insert x S).card+c.mass≤N := by
        have hi := card_insert_le x S
        simp only [ForestShape.mass] at hS
        omega
      have hi := hc hcB (some x) (insert x S) ((mem_filter.mp hx).1) hh
      exact (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)).trans_eq (by ring)
    have hs1 : (∑ x ∈ F,∑ a ∈ Lc x,
        forestBadCount H G s p (insert x (S ∪ forestLabelUsed c a))) ≤
        (s.mass:ℝ)*(N:ℝ)*ε*Z := by
      rw [hZ,mul_sum]
      apply sum_le_sum
      intro x hx
      calc
        _ ≤ ∑ a ∈ Lc x,(s.mass:ℝ)*(N:ℝ)*ε*(Ls.card:ℝ) := by
          apply sum_le_sum
          intro a ha
          apply hs hsB p _ hp
          have hu := card_union_le S (forestLabelUsed c a)
          have hca := forest_label_used_card c a
          have hi := card_insert_le x (S ∪ forestLabelUsed c a)
          simp only [ForestShape.mass] at hS
          omega
        _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
    refine (forest_bad_count_split H G c s p S).trans ?_
    change forestFirstBadCount H G c s p S +
      (∑ x ∈ F,forestBadCount H G c (some x) (insert x S)*(Ls.card:ℝ)) +
      (∑ x ∈ F,∑ a ∈ Lc x,forestBadCount H G s p (insert x (S ∪ forestLabelUsed c a))) ≤
        ((ForestShape.cons c s).mass:ℝ)*(N:ℝ)*ε*Z
    have hh := add_le_add (add_le_add hr hc1) hs1
    refine hh.trans_eq ?_
    simp only [ForestShape.mass,Nat.cast_add,Nat.cast_one]
    ring

end
end JSP960.CriticalQuery.FixedSample
