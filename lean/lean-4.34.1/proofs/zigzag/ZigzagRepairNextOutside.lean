module

public import ZigzagRepairNextWitness
@[expose] public section

/-! For every large cell, all pairs between its inside and outside
vertices have to be absent on free edges of the first term. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {P : Finset (Block n)} {θ β : ℝ} {A R U : Block n}

theorem outside_pairs (dis : (P : Set (Block n)).PairwiseDisjoint id)
    (h : A ∈ P) (U : Block n) :
    (U ∩ A).card * (U \ A).card ≤ (inside U \ internal P).card := by
  have sub : inside U ∩ internal P ⊆ inside (U ∩ A) ∪ inside (U \ A) := by
    intro e he
    obtain ⟨hu,hf⟩ := mem_inter.mp he
    obtain ⟨D,hd,hm⟩ := mem_biUnion.mp hf
    by_cases eq : D = A
    · subst D
      rw [inside_inter]
      exact mem_union_left _ (mem_inter.mpr ⟨hu,hm⟩)
    have hh := disjoint_left.mp (dis hd h eq)
    obtain ⟨hu',hlt⟩ := mem_filter.mp hu
    obtain ⟨u₁,u₂⟩ := mem_product.mp hu'
    obtain ⟨d₁,d₂⟩ := mem_product.mp (mem_filter.mp hm).1
    exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_sdiff.mpr ⟨u₁,hh d₁⟩,mem_sdiff.mpr ⟨u₂,hh d₂⟩⟩,hlt⟩)
  have h₁ := (card_le_card sub).trans (card_union_le _ _)
  rw [inside_size,inside_size] at h₁
  have h₂ := card_sdiff_add_card_inter (inside U) (internal P)
  rw [inside_size] at h₂
  have eq : U.card.choose 2 = (U ∩ A).card.choose 2 + (U \ A).card.choose 2 +
      (U ∩ A).card * (U \ A).card := by
    have add : U.card = (U \ A).card + (U ∩ A).card := (card_sdiff_add_card_inter U A).symm
    apply Nat.cast_injective (R:=ℝ)
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_choose_two,add,Nat.cast_add]
    ring
  omega

def nearSets (A : Block n) (j r : ℕ) :=
  ((A.powersetCard j) ×ˢ (Aᶜ.powersetCard r)).image (fun e => e.1 ∪ e.2)

theorem near_mem (A U : Block n) : U ∈ nearSets A (U ∩ A).card (U \ A).card := by
  exact mem_image.mpr ⟨(U ∩ A,U \ A),mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩,
      mem_powersetCard.mpr ⟨fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,rfl⟩⟩,
    by ext i; simp only [mem_union,mem_inter,mem_sdiff]; tauto⟩

theorem near_size {j r : ℕ} (h : U ∈ nearSets A j r) :
    (U ∩ A).card = j ∧ (U \ A).card = r := by
  obtain ⟨⟨L,R⟩,hmem,rfl⟩ := mem_image.mp h
  obtain ⟨hL,hR⟩ := mem_product.mp hmem
  obtain ⟨l,cl⟩ := mem_powersetCard.mp hL
  obtain ⟨r,cr⟩ := mem_powersetCard.mp hR
  have dr {i} (hi : i ∈ R) := mem_compl.mp (r hi)
  have e : (L ∪ R) ∩ A = L := by
    ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_right (fun t => dr t h.2),fun t => ⟨Or.inl t,l t⟩⟩
  have f : (L ∪ R) \ A = R := by
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun t => h.2 (l t)),fun t => ⟨Or.inr t,dr t⟩⟩
  exact ⟨(congrArg Finset.card e).trans cl,(congrArg Finset.card f).trans cr⟩

theorem near_count (P : Finset (Block n)) (V : Block n) (c : ℕ)
    (ht : 0 ≤ θ) (hp : 0 ≤ β) (dis : (P : Set (Block n)).PairwiseDisjoint id)
    (h : A ∈ P) (cap : A.card ≤ b) (j r : ℕ) :
    finiteMean (fun X => patchDensity P V c θ β X * countIn (nearSets A j r) X) ≤
      (b.choose j:ℝ) * (n:ℝ)^r / 2^(j*r) := by
  have card : (nearSets A j r).card ≤ b.choose j * n^r := by
    refine card_image_le.trans ?_
    rw [card_product,card_powersetCard,card_powersetCard]
    exact Nat.mul_le_mul (Nat.choose_mono j cap) ((Nat.choose_le_pow _ _).trans
      (Nat.pow_le_pow_left ((card_le_univ _).trans_eq (Fintype.card_fin n)) _))
  unfold finiteMean countIn
  simp only [mul_sum]
  rw [sum_comm,sum_div]
  refine le_trans (sum_le_sum (g:=fun _ => 1/(2:ℝ)^(j*r)) fun U hu => ?_) ?_
  · have e := outside_pairs dis h U
    rw [(near_size hu).1,(near_size hu).2] at e
    exact (patchDensity_absence P V c ht hp (inside_subset U)).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) e))
  rw [sum_const,nsmul_eq_mul,mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card) (by positivity)

end Witness

end Response.Zigzag.Replica.FibreRepair
