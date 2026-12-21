module

public import Response.Zigzag.Family
public import Response.Zigzag.Partition
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {I : Type} [Fintype I] {n : ℕ}
def labels (B : I → Finset (Fin n)) :=
  family (fun i => inside (B i)) (fun _ => inside_subset _)

theorem labels_p (B : I → Finset (Fin n)) (i : I) :
    (labels B).p i = ((2:ℝ)^((B i).card.choose 2))⁻¹ := by
  simp [labels,family,inside_size]

theorem labels_cov (B : I → Finset (Fin n)) (i j : I) :
    (labels B).cov i j = (Fintype.card (Graph n):ℝ) * (labels B).p i * (labels B).p j *
      (2^((B i ∩ B j).card.choose 2) - 1) := by
  have hh (G : Graph n) :
      (if i ∈ (labels B).live G ∧ j ∈ (labels B).live G then (1:ℝ) else 0) =
      miss (inside (B i) ∪ inside (B j)) G := by
    simp [miss,labels,family,disjoint_union_right]
  rw [Palm.cov_eq]
  simp only [hh]
  rw [mass_miss (union_subset (inside_subset _) (inside_subset _)),labels_p,labels_p]
  have he := card_union_add_card_inter (inside (B i)) (inside (B j))
  rw [← inside_inter,inside_size,inside_size,inside_size] at he
  have hp := congrArg ((2:ℝ)^·) he
  rw [pow_add,pow_add] at hp
  field_simp
  nlinarith

theorem packing {B : I → Finset (Fin n)} {w : Finset I → ℝ}
    (hn : ∀ A, 0 ≤ w A) (hp : 0 < w ∅)
    (hd : ∀ A, w A ≠ 0 → ∀ i ∈ A, ∀ j ∈ A, j ≠ i → Disjoint (B i) (B j)) :
    Packing (labels B) w := by
  refine ⟨hn,hp,?_⟩
  intro i j hne ha A hi hj
  by_contra hw
  obtain ⟨e,he⟩ := shared ha
  obtain ⟨h₁,h₂⟩ := mem_inter.mp he
  apply disjoint_left.mp (hd A hw i hi j hj hne)
  · exact (mem_product.mp (mem_filter.mp h₁).1).1
  exact (mem_product.mp (mem_filter.mp h₂).1).1
end Response.Zigzag
