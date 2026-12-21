module

public import ZigzagTransLocalized
public import ZigzagTransExcess
@[expose] public section

/-! Single-placement star family and characterization of the
unaccounted part of the forced list. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {c : ℕ} {Z : Finset (Label n (c+1))}

def topFamily (P : Finset (Block n)) (c : ℕ) (H : ER.Edges n) :=
  P.filter fun D => D.card = c ∧ Disjoint (inside D) H

theorem topPack (hp : P ∈ parts V (c+1) k) (hc : 3 ≤ c) (H : ER.Edges n) :
    Pack (topFamily P c H) (internal P \ H) c := by
  refine ⟨hc,fun _ h => (mem_filter.mp h).2.1,?_,?_,?_⟩
  · intro D hd e he
    obtain ⟨hd,_,hh⟩ := mem_filter.mp hd
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨D,hd,he⟩,disjoint_left.mp hh he⟩
  · intro D hd A ha ne
    have hh := (mem_filter.mp hp).2.2.2 D (mem_filter.mp hd).1 A (mem_filter.mp ha).1 ne
    rw [disjoint_iff_inter_eq_empty.mp hh,card_empty]
    omega
  intro x
  refine le_trans (card_le_one.mpr ?_) (by omega)
  intro A ha D hd
  by_contra ne
  exact disjoint_left.mp ((mem_filter.mp hp).2.2.2 _ (mem_filter.mp (mem_filter.mp ha).1).1
    _ (mem_filter.mp (mem_filter.mp hd).1).1 ne) (mem_filter.mp ha).2 (mem_filter.mp hd).2

theorem count_top_family (hp : P ∈ parts V (c+1) k) (H : ER.Edges n) :
    (P.filter (fun D => D.card = c)).card ≤
      (topFamily P c H).card + (internal P ∩ H).card := by
  rw [count_holes hp]
  have e : P.filter (fun D => D.card = c) ⊆
      topFamily P c H ∪ P.filter (fun D => ¬Disjoint (inside D) H) := by
    intro D hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    by_cases a : Disjoint (inside D) H
    · exact mem_union_left _ (mem_filter.mpr ⟨hd,h,a⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hd,a⟩)
  refine (card_le_card e).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  rw [← mul_one (P.filter (fun D => ¬Disjoint (inside D) H)).card,← smul_eq_mul,
    ← sum_const,sum_filter]
  apply sum_le_sum
  intro D _
  split
  · rename_i h
    exact card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h)
  omega

theorem crossing_free (hp : P ∈ parts V b k) (hd : D ∈ P) (x : Fin n) :
    Disjoint (inside (insert x D) \ inside D) (internal P) := by
  apply disjoint_left.mpr
  intro e he hi
  obtain ⟨A,ha,hh⟩ := mem_biUnion.mp hi
  have ne : D ≠ A := fun h => (mem_sdiff.mp he).2 (h.symm ▸ hh)
  have dis := (mem_filter.mp hp).2.2.2 D hd A ha ne
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hh).1
  rcases star_edge he with h|h
  · exact disjoint_left.mp dis h.2 b
  exact disjoint_left.mp dis h.2 a

theorem cap_present (hp : P ∈ parts V (c+1) k) {s : Label n (c+1)}
    (hs : Disjoint (inside s.val) (Zigzag.holes Z))
    (hl : ¬light s.val P (c+1)) :
    s ∈ stars (topFamily P c (Zigzag.holes Z))
      ((internal P \ Zigzag.holes Z) ∪ Zigzag.holes Z) c := by
  unfold light at hl
  push Not at hl
  obtain ⟨D,hd,he⟩ := hl
  have hsize := (mem_Ico.mp (mem_filter.mp
    (mem_powerset.mp (mem_filter.mp hp).1 hd)).2).2
  have hcard := card_le_card (show D ∩ s.val ⊆ D from inter_subset_left)
  have eq := eq_of_subset_of_card_le (show D ∩ s.val ⊆ D from inter_subset_left) (by omega)
  have sub : D ⊆ s.val := inter_eq_left.mp eq
  have dc : D.card = c := by omega
  have size := (mem_powersetCard.mp s.property).2
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (s.val \ D).card = 1 by
    rw [card_sdiff_of_subset sub,size,dc]; omega)
  have e : insert x D = s.val := by
    rw [← singleton_union,← hx,sdiff_union_of_subset sub]
  have xd : x ∉ D := (mem_sdiff.mp (show x ∈ s.val \ D by rw [hx]; simp)).2
  refine mem_filter.mpr ⟨mem_univ _,D,mem_filter.mpr
    ⟨hd,dc,hs.mono_left (Cover.mono_inside sub)⟩,x,⟨xd,?_⟩,e.symm⟩
  exact disjoint_union_right.mpr ⟨(crossing_free hp hd x).mono_right sdiff_subset,
    hs.mono_left (by rw [e]; exact sdiff_subset)⟩
#print axioms cap_present

end Response.Zigzag.Replica.FibreRepair.Transition
end
