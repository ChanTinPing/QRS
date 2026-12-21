module

public import Response.Zigzag.Residue
public import ZigzagTagWeight
@[expose] public section

/-! A set whose pairs are all forced by two proper placements must lie
inside one class of one placement. Thus fully forced tags at the cap
size are precisely the distinct top classes. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

variable {X : Type*} [DecidableEq X]

private def ShareBlock (P : Finset (Finset X)) (a b : X) : Prop :=
  ∃ D ∈ P, a ∈ D ∧ b ∈ D

private theorem shareBlock_unique {P : Finset (Finset X)}
    (dis : (P : Set (Finset X)).PairwiseDisjoint id) {D E : Finset X}
    (hD : D ∈ P) (hE : E ∈ P) {a : X} (ha : a ∈ D) (he : a ∈ E) : D = E := by
  by_contra hn
  exact disjoint_left.mp (dis hD hE hn) ha he

private theorem shares_cover {P Q : Finset (Finset X)} {U : Finset X}
    (pdis : (P : Set (Finset X)).PairwiseDisjoint id) (qdis : (Q : Set (Finset X)).PairwiseDisjoint id)
    (hu : 1 < U.card)
    (pairs : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ShareBlock P a b ∨ ShareBlock Q a b) :
    (∃ D ∈ P, U ⊆ D) ∨ ∃ D ∈ Q, U ⊆ D := by
  by_cases row : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ShareBlock P a b
  · obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp hu
    obtain ⟨D,hD,haD,_⟩ := row a ha b hb hab
    refine Or.inl ⟨D,hD,fun z hz => ?_⟩
    by_cases hz' : a = z
    · exact hz' ▸ haD
    · obtain ⟨E,hE,haE,hzE⟩ := row a ha z hz hz'
      exact (shareBlock_unique pdis hD hE haD haE).symm ▸ hzE
  · push Not at row
    obtain ⟨a,ha,b,hb,hab,missing⟩ := row
    obtain ⟨D,hD,haD,hbD⟩ := (pairs a ha b hb hab).resolve_left missing
    refine Or.inr ⟨D,hD,fun z hz => ?_⟩
    by_contra notin
    have haz : a ≠ z := fun e => notin (e ▸ haD)
    have hbz : b ≠ z := fun e => notin (e ▸ hbD)
    have off {u : X} (hu : u ∈ D) : ¬ ShareBlock Q u z := by
      rintro ⟨E,hE,huE,hzE⟩
      exact notin ((shareBlock_unique qdis hD hE hu huE).symm ▸ hzE)
    obtain ⟨A,hA,haA,hzA⟩ := (pairs a ha z hz haz).resolve_right (off haD)
    obtain ⟨B,hB,hbB,hzB⟩ := (pairs b hb z hz hbz).resolve_right (off hbD)
    exact missing ⟨A,hA,haA,(shareBlock_unique pdis hA hB hzA hzB).symm ▸ hbB⟩

variable {n c : ℕ}

theorem fullyForced_iff_top {P Q : Finset (Block n)} {U : Block n}
    (pdis : (P : Set (Block n)).PairwiseDisjoint id) (qdis : (Q : Set (Block n)).PairwiseDisjoint id)
    (pcap : ∀ D ∈ P, D.card ≤ c) (qcap : ∀ D ∈ Q, D.card ≤ c)
    (hc : 2 ≤ c) (hU : U.card = c) :
    inside U ⊆ (internal P ∪ internal Q) ↔ U ∈ P ∪ Q := by
  constructor
  · intro forced
    have pair {a b : Fin n} (ha : a ∈ U) (hb : b ∈ U) (hab : a < b) :
        ShareBlock P a b ∨ ShareBlock Q a b := by
      have e : (a,b) ∈ inside U := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩
      have from_internal {A : Finset (Block n)} (h : (a,b) ∈ internal A) : ShareBlock A a b := by
        obtain ⟨D,hD,he⟩ := mem_biUnion.mp h
        exact ⟨D,hD,mem_product.mp (mem_filter.mp he).1⟩
      exact (mem_union.mp (forced e)).imp from_internal from_internal
    have all (a : Fin n) (ha : a ∈ U) (b : Fin n) (hb : b ∈ U) (hab : a ≠ b) :
        ShareBlock P a b ∨ ShareBlock Q a b := by
      rcases lt_or_gt_of_ne hab with h|h
      · exact pair ha hb h
      · have rev {A : Finset (Block n)} (h : ShareBlock A b a) : ShareBlock A a b := by
          obtain ⟨D,hD,hb,ha⟩ := h
          exact ⟨D,hD,ha,hb⟩
        exact (pair hb ha h).imp rev rev
    have covered := shares_cover pdis qdis (by omega : 1 < U.card) all
    rcases covered with ⟨D,hD,sub⟩|⟨D,hD,sub⟩
    · have eq := eq_of_subset_of_card_le sub (hU.symm ▸ pcap D hD)
      exact mem_union_left _ (eq.symm ▸ hD)
    · have eq := eq_of_subset_of_card_le sub (hU.symm ▸ qcap D hD)
      exact mem_union_right _ (eq.symm ▸ hD)
  · intro h e he
    exact (mem_union.mp h).elim (fun h => mem_union_left _ (mem_biUnion.mpr ⟨U,h,he⟩))
      (fun h => mem_union_right _ (mem_biUnion.mpr ⟨U,h,he⟩))

theorem forcedTags_pair {P Q : Finset (Block n)}
    (pdis : (P : Set (Block n)).PairwiseDisjoint id) (qdis : (Q : Set (Block n)).PairwiseDisjoint id)
    (pcap : ∀ D ∈ P, D.card ≤ c) (qcap : ∀ D ∈ Q, D.card ≤ c) (hc : 2 ≤ c) :
    (forcedTags (internal P ∪ internal Q) (univ : Finset (Label n c)) (fun U => inside U.val)).image Subtype.val =
      (P ∪ Q).filter (fun U => U.card = c) := by
  ext U
  constructor
  · intro hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have card := (mem_powersetCard.mp i.property).2
    exact mem_filter.mpr ⟨(fullyForced_iff_top pdis qdis pcap qcap hc card).mp (mem_filter.mp hi).2,card⟩
  · intro hU
    obtain ⟨hU,card⟩ := mem_filter.mp hU
    let i : Label n c := ⟨U,mem_powersetCard.mpr ⟨subset_univ _,card⟩⟩
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,
      (fullyForced_iff_top pdis qdis pcap qcap hc card).mpr hU⟩,rfl⟩

end Response.Zigzag.Replica.FibreRepair
