module

public import Response.Zigzag.Plant
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n b : ℕ}
def miss (E : ER.Edges n) (G : Graph n) : ℝ := if Disjoint G.val E then 1 else 0

theorem mass_miss {E : ER.Edges n} (he : E ⊆ ER.pairs n) :
    ∑ G : Graph n, miss E G = (Fintype.card (Graph n):ℝ) / 2^E.card := by
  have h := density (fun _ => (1:ℝ)) he
  rw [← graph_sum,← graph_sum] at h
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans h.symm)

theorem miss_union (S T : ER.Edges n) (G : Graph n) :
    miss S G * miss T G = miss (S ∪ T) G := by
  simp only [miss,disjoint_union_right]
  split_ifs <;> simp_all

theorem miss_sum (b : ℕ) (G : Graph n) :
    (count b G:ℝ) = ∑ s : Label n b, miss (inside s.val) G := by
  simp only [miss,← sum_filter,sum_const,nsmul_eq_mul,mul_one,count]

theorem inside_inter (s t : Finset (Fin n)) : inside (s ∩ t) = inside s ∩ inside t := by
  ext
  simp [inside]
  tauto

theorem joint (s t : Label n b) : ((2:ℝ)^(b.choose 2)) ^ 2 *
    ∑ G : Graph n, miss (inside s.val) G * miss (inside t.val) G =
      Fintype.card (Graph n) * (2:ℝ)^((s.val ∩ t.val).card.choose 2) := by
  simp only [miss_union]
  rw [mass_miss (union_subset (inside_subset s.val) (inside_subset t.val))]
  have h := card_union_add_card_inter (inside s.val) (inside t.val)
  rw [← inside_inter,inside_size,inside_size,inside_size,(mem_powersetCard.mp s.property).2,
    (mem_powersetCard.mp t.property).2] at h
  rw [sq,← pow_add,← h,pow_add]
  field_simp
end Response.Zigzag
