module

public import ZigzagTransUnique
@[expose] public section

/-! Verification of the star-layer screening estimates for the
actual observed list and the first generic layer. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard
variable {c : ℕ} {U : Finset (Block n)} {D : Block n} {x : Fin n}
  {s l : Label n (c+1)}

variable {Z : Finset (Label n (c+1))}

theorem first_inter (h : Pack U F c) (hd : D ∈ U) (hl : l ∈ firstList Z F) :
    (D ∩ l.val).card ≤ 2 := by
  have a : (inside l.val ∩ F).card ≤ 1 := by
    rcases mem_union.mp hl with hg|hu
    · exact (mem_filter.mp hg).2.2.le
    rw [disjoint_iff_inter_eq_empty.mp (unchanged_disjoint hu),card_empty]
    omega
  have e : (D ∩ l.val).card.choose 2 ≤ 1 := by
    rw [← inside_size,inside_inter,inter_comm]
    exact (card_le_card (inter_subset_inter Subset.rfl (h.forced D hd))).trans a
  by_contra! hn
  have p := Nat.choose_mono 2 (show 3 ≤ (D ∩ l.val).card by omega)
  exact (by norm_num [Nat.choose] at p; omega)

theorem is_pending (h : Pack U F c) :
    stars U (F ∪ Zigzag.holes Z) c ⊆ pending Z := by
  intro s hs
  refine mem_sdiff.mpr ⟨mem_univ _,fun hy => ?_⟩
  have he := req_size h (E := F ∪ Zigzag.holes Z) subset_union_left hs
  have inc : inside s.val ⊆ F ∪ Zigzag.holes Z :=
    fun e hx => mem_union_right _ (mem_biUnion.mpr ⟨s,hy,hx⟩)
  rw [req,sdiff_eq_empty_iff_subset.mpr inc,card_empty] at he
  have := h.large
  omega

theorem stars_disjoint (h : Pack U F c) :
    Disjoint (stars U E c) (firstList Z F) := by
  apply disjoint_left.mpr
  intro s hs hl
  obtain ⟨_,D,hd,x,_,es⟩ := mem_filter.mp hs
  have e := first_inter h hd hl
  rw [es,inter_eq_left.mpr (subset_insert x D),h.size D hd] at e
  have := h.large
  omega

theorem star_screen (h : Pack U F c) (he : F ⊆ E) :
    Screened (stars U E c) (stars U E c ∪ firstList Z F) E c ((c+1).choose 2 * 4) := by
  refine ⟨fun _ hs => req_size h he hs,fun l _ => neighbors h he l,?_⟩
  intro l hl s hs
  obtain ⟨ha,ne,hn⟩ := mem_filter.mp hs
  obtain ⟨_,D,hd,x,hx,es⟩ := mem_filter.mp ha
  obtain ⟨e,hl',he'⟩ := not_disjoint_iff.mp hn
  rw [req_star h he hd hx es] at he' ⊢
  have xv : x ∈ l.val := by
    obtain ⟨a,b⟩ := leaf_or_center hl'
    rcases star_edge he' with h|h
    · exact h.1 ▸ a
    exact h.1 ▸ b
  refine (common_star hx.1 xv).trans ?_
  rcases mem_union.mp hl with h'|h'
  · obtain ⟨_,D',hd',y,_,el⟩ := mem_filter.mp h'
    rw [el]
    apply thin_overlap h hd hd'
    rintro rfl
    rw [el] at xv
    have eq := (mem_insert.mp xv).resolve_right hx.1
    exact ne (Subtype.ext (es.trans (by rw [eq,el])))
  exact first_inter h hd h'
#print axioms star_screen

end Response.Zigzag.Replica.FibreRepair.Transition
end
