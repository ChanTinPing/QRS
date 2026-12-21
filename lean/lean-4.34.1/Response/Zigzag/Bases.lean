module

public import Response.Zigzag.Clash
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cover
open Residue
variable {n b : ℕ} {S T U : Block n} {G : Graph n} {s t : Label n b}

theorem mono_inside (h : S ⊆ T) : inside S ⊆ inside T := by
  intro e he
  obtain ⟨hh,h'⟩ := mem_filter.mp he
  obtain ⟨h₁,h₂⟩ := mem_product.mp hh
  exact mem_filter.mpr ⟨mem_product.mpr ⟨h h₁,h h₂⟩,h'⟩

theorem clear (hs : s ∈ seen G b) : Disjoint G.val (inside s.val) := (mem_filter.mp hs).2

theorem clear_bare (hs : s ∈ seen G b) : bare s.val G := by
  rw [bare,disjoint_iff_inter_eq_empty.mp (clear hs).symm,card_empty]
  exact Nat.zero_le _

theorem pair_bare (hs : s ∈ seen G b) (ht : t ∈ seen G b)
    (hu : (s.val ∪ t.val).card = b+1) : bare (s.val ∪ t.val) G := by
  have he : inside s.val ∪ inside t.val ⊆ inside (s.val ∪ t.val) :=
    union_subset (mono_inside subset_union_left) (mono_inside subset_union_right)
  have hc : inside (s.val ∪ t.val) ∩ G.val ⊆ inside (s.val ∪ t.val) \ (inside s.val ∪ inside t.val) :=
    fun e hh => mem_sdiff.mpr ⟨(mem_inter.mp hh).1,disjoint_left.mp
      (disjoint_union_right.mpr ⟨clear hs,clear ht⟩) (mem_inter.mp hh).2⟩
  refine le_trans (card_le_card hc) ?_
  have h₁ := card_sdiff_add_card_eq_card he
  have h₂ := card_union_add_card_inter (inside s.val) (inside t.val)
  have h₃ := card_union_add_card_inter s.val t.val
  have h₄ := (mem_powersetCard.mp s.property).2
  have h₅ := (mem_powersetCard.mp t.property).2
  rw [inside_size,hu,Nat.choose_succ_succ,Nat.choose_one_right] at h₁
  rw [← inside_inter,inside_size,inside_size,inside_size,h₄,h₅] at h₂
  have hi : (s.val ∩ t.val).card.succ = b := by omega
  have hh := Nat.choose_succ_succ (s.val ∩ t.val).card 1
  rw [hi,Nat.choose_one_right] at hh
  simp only [show Nat.succ 1 = 2 from rfl] at h₁ hh
  omega
end Cover

namespace Cover
open Residue
variable {n b : ℕ} {S T U : Block n} {G : Graph n} {s t : Label n b}

def bases (b : ℕ) (G : Graph n) := (menu n b).filter (fun U => bare U G ∧
  (∃ s ∈ seen G b, s.val ⊆ U) ∧
  (U.card = b → ∀ V : Block n, V.card = b+1 → bare V G → ¬ U ⊆ V))

theorem mem_base (hs : S ∈ bases b G) : S ∈ menu n b ∧ bare S G ∧
    (∃ s ∈ seen G b, s.val ⊆ S) ∧
    (S.card = b → ∀ V : Block n, V.card = b+1 → bare V G → ¬ S ⊆ V) :=
  mem_filter.mp hs

theorem size_options (hs : S ∈ menu n b) : S.card = b ∨ S.card = b+1 :=
  (mem_union.mp hs).imp (fun h => (mem_powersetCard.mp h).2) (fun h => (mem_powersetCard.mp h).2)

theorem base_covers (b : ℕ) (G : Graph n) : covers (seen G b) (bases b G) := by
  constructor
  · intro e he
    obtain ⟨s,hs,hh⟩ := mem_biUnion.mp he
    have hc := (mem_powersetCard.mp s.property).2
    by_cases h : ∃ V : Block n, V.card = b+1 ∧ bare V G ∧ s.val ⊆ V
    · obtain ⟨V,hv,hg,h'⟩ := h
      exact mem_biUnion.mpr ⟨V,mem_filter.mpr ⟨mem_union_right _
        (mem_powersetCard.mpr ⟨subset_univ _,hv⟩),hg,⟨s,hs,h'⟩,fun h => (by omega)⟩,mono_inside h' hh⟩
    exact mem_biUnion.mpr ⟨s.val,mem_filter.mpr ⟨mem_union_left _ s.property,clear_bare hs,
      ⟨s,hs,Subset.refl _⟩,fun _ V hv hg h' => h ⟨V,hv,hg,h'⟩⟩,hh⟩
  intro U hu
  obtain ⟨hm,_,⟨s,hs,h'⟩,_⟩ := mem_base hu
  refine ⟨s,hs,?_⟩
  have := size_options hm
  have := (mem_powersetCard.mp s.property).2
  have := card_sdiff_add_card_eq_card h'
  omega

end Cover

namespace Cover
open Residue
variable {n b : ℕ} {S T U : Block n} {G : Graph n} {s t : Label n b}

theorem isolated (hg : G ∉ clash n b 2) (hs : S ∈ bases b G) (ht : T ∈ bases b G)
    (hne : S ≠ T) (hc : S.card = b) : (S ∩ T).card ≤ 3 := by
  obtain ⟨_,_,⟨s,h₁,h₂⟩,h₃⟩ := mem_base hs
  obtain ⟨hm,hg',⟨t,h₄,h₅⟩,_⟩ := mem_base ht
  have ha := (mem_powersetCard.mp s.property).2
  have hb := (mem_powersetCard.mp t.property).2
  have hx := eq_of_subset_of_card_le h₂ (by omega)
  subst S
  have hd : ¬ s.val ⊆ T := by
    rcases size_options hm with h|h
    · exact fun h' => hne (eq_of_subset_of_card_le h' (by omega))
    exact h₃ hc _ h hg'
  have hu : (s.val ∪ t.val).card ≠ b+1 := fun hh =>
    h₃ hc _ hh (pair_bare h₁ h₄ hh) subset_union_left
  have hv : b < (s.val ∪ t.val).card := by
    by_contra! h
    have := eq_of_subset_of_card_le (show t.val ⊆ s.val ∪ t.val from subset_union_right) (by omega)
    exact hd (Subset.trans (show s.val ⊆ s.val ∪ t.val from subset_union_left) (this ▸ h₅))
  have hi := card_union_add_card_inter s.val t.val
  have hz : (s.val ∩ t.val).card < 3 := by
    by_contra! hh
    exact hg (mem_filter.mpr ⟨mem_univ _,s.val,s.property,t.val,t.property,
      clear_bare h₁,clear_bare h₄,hh,by omega⟩)
  have := card_sdiff_add_card_inter (s.val ∩ T) t.val
  have := card_le_card (show (s.val ∩ T) \ t.val ⊆ T \ t.val from
    sdiff_subset_sdiff inter_subset_right (Subset.refl _))
  have := card_le_card (show s.val ∩ T ∩ t.val ⊆ s.val ∩ t.val from
    inter_subset_inter inter_subset_left (Subset.refl _))
  have := card_sdiff_add_card_eq_card h₅
  have := size_options hm
  omega

theorem separate (hg : G ∉ clash n b 2) (hg' : G ∉ clash n (b+1) 1)
    (hs : S ∈ bases b G) (ht : T ∈ bases b G) (hne : S ≠ T) : (S ∩ T).card ≤ 3 := by
  rcases size_options (mem_base hs).1 with h|h
  · exact isolated hg hs ht hne h
  rcases size_options (mem_base ht).1 with h'|h'
  · rw [inter_comm]
    exact isolated hg ht hs hne.symm h'
  have hi : (S ∩ T).card < b+1 := by
    by_contra! hh
    exact hne ((eq_of_subset_of_card_le (show S ∩ T ⊆ S from inter_subset_left)
      (by omega)).symm.trans (eq_of_subset_of_card_le inter_subset_right (by omega)))
  by_contra! hh
  exact hg' (mem_filter.mpr ⟨mem_univ _,S,mem_powersetCard.mpr ⟨subset_univ _,h⟩,
    T,mem_powersetCard.mpr ⟨subset_univ _,h'⟩,(mem_base hs).2.1,(mem_base ht).2.1,by omega,by omega⟩)

end Cover
#print axioms Cover.separate

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cover
open Residue
variable {n b : ℕ} {S T U : Block n} {B : Finset (Block n)}

def neighbours (S : Block n) (B : Finset (Block n)) :=
  B.filter (fun T => T ≠ S ∧ 2 ≤ (S ∩ T).card)

def limited (B : Finset (Block n)) :=
  (∀ S ∈ B, ∀ T ∈ B, S ≠ T → (S ∩ T).card ≤ 3) ∧
  (∀ S ∈ B, (neighbours S B).card ≤ 3)

theorem sub_limited {C : Finset (Block n)} (h : limited B) (hc : C ⊆ B) : limited C := by
  refine ⟨fun S hs T ht => h.1 S (hc hs) T (hc ht),fun S hs =>
    le_trans (card_le_card ?_) (h.2 S (hc hs))⟩
  exact filter_subset_filter _ hc

theorem union_lower (h : limited B) :
    ∑ S ∈ B, S.card.choose 2 ≤ 9*B.card + (B.biUnion inside).card := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert S B hs ih =>
    have hb : B ⊆ insert S B := subset_insert _ _
    have hi := ih (sub_limited h hb)
    have hh := h.2 S (mem_insert_self _ _)
    let L := neighbours S (insert S B)
    let f (T : Block n) := inside (S ∩ T)
    have hf : inside S ∩ B.biUnion inside ⊆ L.biUnion f := by
      intro e he
      obtain ⟨he,h'⟩ := mem_inter.mp he
      obtain ⟨T,ht,hT⟩ := mem_biUnion.mp h'
      have hx : e ∈ f T := by rw [show f T = _ from inside_inter S T]; exact mem_inter.mpr ⟨he,hT⟩
      have hy : 2 ≤ (S ∩ T).card := by
        have hn := card_pos.mpr (show (inside (S ∩ T)).Nonempty from ⟨e,hx⟩)
        rw [inside_size] at hn
        exact Nat.le_of_not_gt fun h => (Nat.ne_of_gt hn) (Nat.choose_eq_zero_of_lt h)
      exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨hb ht,fun eq => hs (eq ▸ ht),hy⟩,hx⟩
    have hu : (inside S ∩ B.biUnion inside).card ≤ 9 := by
      refine le_trans (card_le_card hf) (le_trans card_biUnion_le ?_)
      have ht (T) (ht : T ∈ L) : (f T).card ≤ 3 := by
        rw [show f T = inside (S ∩ T) from rfl,inside_size]
        exact le_trans (Nat.choose_mono _ (h.1 S (mem_insert_self _ _) T
          (mem_filter.mp ht).1 (mem_filter.mp ht).2.1.symm)) (by decide)
      refine le_trans (sum_le_sum ht) ?_
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right 3 hh
    have hx := card_union_add_card_inter (inside S) (B.biUnion inside)
    rw [inside_size] at hx
    rw [sum_insert hs,card_insert_of_notMem hs,biUnion_insert]
    omega
end Cover

namespace Cover
open Residue
variable {n b : ℕ} {S T U : Block n} {B : Finset (Block n)}

def premium (b : ℕ) := allowance b * 2^9

theorem payment (A : Finset (Graph n)) (b : ℕ) (h : limited B) (hb : B ⊆ menu n b) :
    tally A (fun G => B ⊆ bases b G) ≤
      Fintype.card (Graph n) * ∏ S ∈ B, pay (premium b) S := by
  have hf (S : B) : S.val.card ≤ b+1 := by
    have := size_options (hb S.property)
    omega
  have hh := simultaneous A Subtype.val hf
  have he : univ.biUnion (fun S : B => inside S.val) = B.biUnion inside := by
    ext e
    simp
  rw [show Fintype.card B = B.card from Fintype.card_coe B,he] at hh
  refine le_trans (tally_le A (fun G _ hg S => (mem_base (hg S.property)).2.1)) (hh.trans ?_)
  unfold pay premium
  rw [prod_div_distrib,prod_const,prod_pow_eq_pow_sum,mul_pow,← pow_mul,
    div_le_iff₀ (by positivity),← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have he' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (union_lower h)
  rw [pow_add] at he'
  have ha : 0 ≤ allowance b := by unfold allowance; positivity
  linarith [mul_le_mul_of_nonneg_left he'
    (show (0:ℝ) ≤ Fintype.card (Graph n) * allowance b ^ B.card by positivity)]

theorem base_moment (A : Finset (Graph n)) (b : ℕ) (h : ∀ G ∈ A, limited (bases b G)) :
    moment A (bases b) (pay (premium b)) := by
  intro I _ f hf
  let B := univ.image f
  have he (G : Graph n) : (∀ i, f i ∈ bases b G) ↔ B ⊆ bases b G := by
    simp [B,image_subset_iff]
  have hc : ∏ i, pay (premium b) (f i) = ∏ S ∈ B, pay (premium b) S :=
    (prod_image hf.injOn).symm
  rw [hc]
  by_cases hh : ∃ G ∈ A, B ⊆ bases b G
  · obtain ⟨G,hg,hb⟩ := hh
    exact le_trans (tally_le A (fun H _ hh => (he H).mp hh))
      (payment A b (sub_limited (h G hg) hb) fun _ hx => (mem_base (hb hx)).1)
  have hn : tally A (fun G => ∀ i, f i ∈ bases b G) ≤ tally A (fun _ => False) :=
    tally_le A fun G hg h' => hh ⟨G,hg,(he G).mp h'⟩
  have hz : tally A (fun _ => False) = 0 := by simp [tally]
  rw [hz] at hn
  refine le_trans hn (mul_nonneg (by positivity) (prod_nonneg fun _ _ => ?_))
  unfold pay premium allowance
  positivity
end Cover
#print axioms Cover.base_moment

end Response.Zigzag.Replica
end
