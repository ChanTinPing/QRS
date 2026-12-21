module

public import ZigzagTransTop
public import ZigzagPosMomRow
@[expose] public section

/-! For a pair, keep all complete rows. From the columns retain
only those with no forced pair shared with a row. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

open Residue Hazard Slots
variable {n b k M : ℕ} {V S D T : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {d : ℝ} {e f : Pair n}

variable {c l K : ℕ} {Q : Finset (Block n)} {W : Block n}

private theorem family_slot (hp : P ∈ parts V (c+1) k) (H : ER.Edges n) (x : Fin n) :
    ((topFamily P c H).filter (fun D => x ∈ D)).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro A ha D hd
  by_contra ne
  exact disjoint_left.mp ((mem_filter.mp hp).2.2.2 _ (mem_filter.mp (mem_filter.mp ha).1).1
    _ (mem_filter.mp (mem_filter.mp hd).1).1 ne) (mem_filter.mp ha).2 (mem_filter.mp hd).2

theorem cross_pack (hp : P ∈ parts V (c+1) k) (hq : Q ∈ parts W (c+1) l)
    (hc : 3 ≤ c) (hk : k ≤ n) (hl : l ≤ n)
    (hP : (internal P ∩ H).card ≤ M) (hQ : (internal Q ∩ H).card ≤ M)
    (hK : (internal P ∩ internal Q).card ≤ K) :
    ∃ U, Pack U ((internal P ∪ internal Q) \ H) c ∧ U.card ≤ 2*n ∧
      (topBlocks P c).card + (topBlocks Q c).card ≤ U.card + (2*M + K) := by
  let A := topFamily P c H
  let B := topFamily Q c (H ∪ internal P)
  have u : Pack A (internal P \ H) c := topPack hp hc _
  have v : Pack B (internal Q \ (H ∪ internal P)) c := topPack hq hc _
  have thin (D : Block n) (hd : D ∈ A) (E : Block n) (he : E ∈ B) : (D ∩ E).card ≤ 1 := by
    by_contra! high
    have pos : 0 < (inside (D ∩ E)).card := by
      rw [inside_size]
      exact Nat.choose_pos high
    obtain ⟨e,em⟩ := card_pos.mp pos
    rw [inside_inter] at em
    obtain ⟨d,f⟩ := mem_inter.mp em
    exact (mem_sdiff.mp (v.forced E he f)).2
      (mem_union_right _ (mem_sdiff.mp (u.forced D hd d)).1)
  have dis : Disjoint A B := by
    refine disjoint_left.mpr fun D hd he => ?_
    have s := thin D hd D he
    rw [inter_self,u.size D hd] at s
    omega
  have a : A.card ≤ n :=
    (card_le_card (show A ⊆ P from filter_subset _ _)).trans ((mem_filter.mp hp).2.1.le.trans hk)
  have b : B.card ≤ n :=
    (card_le_card (show B ⊆ Q from filter_subset _ _)).trans ((mem_filter.mp hq).2.1.le.trans hl)
  refine ⟨A ∪ B,⟨hc,?_,?_,?_,?_⟩,?_,?_⟩
  · intro D hd
    exact (mem_union.mp hd).elim (u.size D) (v.size D)
  · intro D hd e he
    rcases mem_union.mp hd with g|g
    · obtain ⟨z,w⟩ := mem_sdiff.mp (u.forced D g he)
      exact mem_sdiff.mpr ⟨mem_union_left _ z,w⟩
    obtain ⟨z,w⟩ := mem_sdiff.mp (v.forced D g he)
    exact mem_sdiff.mpr ⟨mem_union_right _ z,fun r => w (mem_union_left _ r)⟩
  · intro D hd E he ne
    rcases mem_union.mp hd with d|d <;> rcases mem_union.mp he with e|e
    · exact u.thin D d E e ne
    · exact thin D d E e
    · rw [inter_comm]
      exact thin E e D d
    · exact v.thin D d E e ne
  · intro x
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add (family_slot hp _ x) (family_slot hq _ x))
  · rw [card_union_of_disjoint dis]
    omega
  have left : (topBlocks P c).card ≤ A.card + M :=
    (count_top_family hp H).trans (Nat.add_le_add_left hP _)
  have right : (topBlocks Q c).card ≤ B.card + (M+K) := by
    refine (count_top_family hq (H ∪ internal P)).trans (Nat.add_le_add_left ?_ _)
    rw [inter_union_distrib_left,inter_comm (internal Q) (internal P)]
    exact (card_union_le _ _).trans (Nat.add_le_add hQ hK)
  rw [card_union_of_disjoint dis]
  omega

#print axioms cross_pack
end Response.Zigzag.Replica.FibreRepair.Transition