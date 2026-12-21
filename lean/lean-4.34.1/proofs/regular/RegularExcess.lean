module

public import RegularMaximal
@[expose] public section

/-! A union of cycles has at least as many edges as vertices.
Two distinct cycles meeting at a vertex force a strict inequality,
even if further cycles in the selection contribute no new edges. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit


variable {n d : ℕ}
local notation "Pattern" => Pins (socket n d)

structure Circuit (P : Pattern) : Prop where
  balanced : (vertices P).card = P.card
  forest : ∀ Q : Pattern, Q ⊂ P → Q.Nonempty → Q.card < (vertices Q).card
  pins : (endpoints P.toList).Nodup

theorem vertices_mono {P Q : Pattern} (h : P ⊆ Q) : vertices P ⊆ vertices Q :=
  union_subset_union (image_mono _ h) (image_mono _ h)

theorem vertices_union (P Q : Pattern) : vertices (P ∪ Q) = vertices P ∪ vertices Q := by
  simp only [vertices, image_union]
  ac_rfl

private theorem intersection_bound {P : Pattern} (hp : Circuit P) (Q : Pattern) :
    (P ∩ Q).card ≤ (vertices P ∩ vertices Q).card := by
  have h : vertices (P ∩ Q) ⊆ vertices P ∩ vertices Q :=
    subset_inter (vertices_mono inter_subset_left) (vertices_mono inter_subset_right)
  refine le_trans ?_ (card_le_card h)
  rcases (inter_subset_left (s₁ := P) (s₂ := Q)).eq_or_ssubset with he | hs
  · rw [he,hp.balanced]
  rcases eq_empty_or_nonempty (P ∩ Q) with he | hn
  · simp [he]
  exact (hp.forest _ hs hn).le

private theorem grow {P : Pattern} (hp : Circuit P) (Q : Pattern) :
    (vertices (P ∪ Q)).card + Q.card ≤ (P ∪ Q).card + (vertices Q).card := by
  rw [vertices_union]
  have h := intersection_bound hp Q
  have a := card_union_add_card_inter P Q
  have b := card_union_add_card_inter (vertices P) (vertices Q)
  have c := hp.balanced
  omega

private theorem collision {P Q : Pattern} (hp : Circuit P) (hq : Circuit Q)
    (hne : P ≠ Q) (hc : ¬ Disjoint (vertices P) (vertices Q)) :
    (vertices (P ∪ Q)).card < (P ∪ Q).card := by
  have h : (P ∩ Q).card < (vertices P ∩ vertices Q).card := by
    rcases eq_empty_or_nonempty (P ∩ Q) with he | hn
    · rw [he,card_empty]
      exact card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hc)
    have hsub : vertices (P ∩ Q) ⊆ vertices P ∩ vertices Q :=
      subset_inter (vertices_mono inter_subset_left) (vertices_mono inter_subset_right)
    refine lt_of_lt_of_le ?_ (card_le_card hsub)
    by_cases h : P ∩ Q = P
    · exact hq.forest _ ⟨inter_subset_right,
        fun h' => hne (h.symm.trans (Subset.antisymm inter_subset_right h'))⟩ hn
    exact hp.forest _ ⟨inter_subset_left,fun h' => h (Subset.antisymm inter_subset_left h')⟩ hn
  rw [vertices_union]
  have a := card_union_add_card_inter P Q
  have b := card_union_add_card_inter (vertices P) (vertices Q)
  have c := hp.balanced
  have e := hq.balanced
  omega

theorem circuit_excess (s : Finset Pattern) (h : ∀ P ∈ s, Circuit P) :
    (vertices (s.biUnion id)).card ≤ (s.biUnion id).card := by
  induction s using Finset.induction_on with
  | empty => simp [vertices]
  | @insert P s _ ih =>
    rw [biUnion_insert, id_eq]
    have b := grow (h P (mem_insert_self _ _)) (s.biUnion id)
    have c := ih fun Q hQ => h Q (mem_insert_of_mem hQ)
    omega

theorem circuit_disjoint (s : Finset Pattern) (h : ∀ P ∈ s, Circuit P)
    (he : (s.biUnion id).card ≤ (vertices (s.biUnion id)).card) :
    (s : Set Pattern).PairwiseDisjoint vertices := by
  intro P hp Q hq hn
  by_contra hc
  have h₀ := collision (h P hp) (h Q hq) hn hc
  have aux (t : Finset Pattern) (ht : ∀ R ∈ t, Circuit R) :
      (vertices (t.biUnion id ∪ (P ∪ Q))).card < (t.biUnion id ∪ (P ∪ Q)).card := by
    induction t using Finset.induction_on with
    | empty => simpa using h₀
    | @insert R t _ ih =>
      rw [biUnion_insert, id_eq, union_assoc]
      have a := grow (ht R (mem_insert_self _ _)) (t.biUnion id ∪ (P ∪ Q))
      have b := ih fun S hS => ht S (mem_insert_of_mem hS)
      omega
  have hs : P ∪ Q ⊆ s.biUnion id :=
    union_subset (subset_biUnion_of_mem id hp) (subset_biUnion_of_mem id hq)
  have ha := aux s h
  rw [union_eq_left.mpr hs] at ha
  exact he.not_gt ha

#print axioms circuit_disjoint
end Response.Regular.PairingLimit
