module

public import ZigzagTransPack
@[expose] public section

/-! Endpoint incidence bounds both the number of blocked centers
and the total number of neighbors of a fixed candidate. In
particular a maximum-degree estimate on the hole graph is unnecessary. -/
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

def contacts (U : Finset (Block n)) (e : Pair n) :=
  ((U.filter fun D => e.1 ∈ D) ×ˢ {e.2}) ∪ ((U.filter fun D => e.2 ∈ D) ×ˢ {e.1})

theorem contacts_card (h : Pack U F c) (e : Pair n) : (contacts U e).card ≤ 4 := by
  unfold contacts
  refine card_union_le _ _ |>.trans ?_
  rw [card_product,card_product,card_singleton,card_singleton,mul_one,mul_one]
  exact Nat.add_le_add (h.degree _) (h.degree _)

theorem contact_mem {e : Pair n} (hd : D ∈ U) (he : e ∈ inside (insert x D) \ inside D) :
    (D,x) ∈ contacts U e := by
  rcases star_edge he with h | h
  · exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨hd,h.2⟩,mem_singleton.mpr h.1.symm⟩)
  exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hd,h.2⟩,mem_singleton.mpr h.1.symm⟩)

theorem incident_count (h : Pack U F c) (E : ER.Edges n) :
    (E.biUnion (contacts U)).card ≤ E.card * 4 := by
  rw [← smul_eq_mul,← sum_const]
  exact card_biUnion_le.trans (sum_le_sum fun e _ => contacts_card h e)

def extend (p : Block n × Fin n) := insert p.2 p.1

theorem neighbors (h : Pack U F c) (he : F ⊆ E) (l : Label n (c+1)) :
    (affected (stars U E c) E l).card ≤ (c+1).choose 2 * 4 := by
  have sub : (affected (stars U E c) E l).image Subtype.val ⊆
      ((inside l.val).biUnion (contacts U)).image extend := by
    intro S hS
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hS
    obtain ⟨ha,_,hb⟩ := mem_filter.mp hs
    obtain ⟨_,D,hd,x,hx,es⟩ := mem_filter.mp ha
    obtain ⟨e,hl,hi⟩ := not_disjoint_iff.mp hb
    rw [req_star h he hd hx es] at hi
    exact mem_image.mpr ⟨(D,x),mem_biUnion.mpr
      ⟨e,(mem_sdiff.mp hl).1,contact_mem hd hi⟩,es.symm⟩
  rw [← card_image_of_injective _ Subtype.val_injective]
  refine (card_le_card sub).trans (card_image_le.trans ((incident_count h _).trans ?_))
  rw [inside_size,(mem_powersetCard.mp l.property).2]

def eligible (U : Finset (Block n)) (E : ER.Edges n) :=
  (U ×ˢ (univ : Finset (Fin n))).filter (fun p => clear E p.1 p.2)

theorem eligible_count (h : Pack U F c) (E : ER.Edges n) :
    U.card*n ≤ (eligible U E).card + U.card*c + E.card*4 := by
  let V := U ×ˢ (univ : Finset (Fin n))
  let W := U.biUnion (fun D => {D} ×ˢ D)
  have hw : W.card ≤ U.card*c := by
    rw [← smul_eq_mul,← sum_const]
    exact card_biUnion_le.trans (sum_le_sum fun D hd => by
      rw [card_product,card_singleton,one_mul,h.size D hd])
  have sub : V ⊆ (eligible U E ∪ W) ∪ E.biUnion (contacts U) := by
    rintro ⟨D,x⟩ hv
    have hd := (mem_product.mp hv).1
    by_cases hx : x ∈ D
    · exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨D,hd,mem_product.mpr ⟨mem_singleton_self _,hx⟩⟩))
    by_cases hc : clear E D x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv,hc⟩))
    obtain ⟨e,he,h'⟩ := not_disjoint_iff.mp (show ¬Disjoint _ E from fun p => hc ⟨hx,p⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,h',contact_mem hd he⟩)
  have h' : V.card = U.card*n := by rw [card_product,card_univ,Fintype.card_fin]
  rw [← h']
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left hw _)) (incident_count h _)))
#print axioms eligible_count

end Response.Zigzag.Replica.FibreRepair.Transition
end
