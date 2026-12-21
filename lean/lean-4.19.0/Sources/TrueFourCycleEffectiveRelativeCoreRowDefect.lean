module

public import TrueFourCycleEffectiveOccupiedOfferRoles
public import BookPrivateCavityBannedPairIntegration
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

theorem effective_offer_vertex_card (t : Offer) : (effectiveOfferVertices t).card=3 := by
  have h₁ := t.ab
  have h₂ := t.bc
  unfold effectiveOfferVertices
  rw [Finset.card_insert_of_not_mem,Finset.card_insert_of_not_mem,Finset.card_singleton]
  · simpa using h₂.ne
  · simp [h₁.ne,h₁.trans h₂ |>.ne]

theorem effective_offer_edge_endpoints {e : Edge} {t : Offer}
    (he : e∈faceEdges t) : e.1∈effectiveOfferVertices t ∧ e.2∈effectiveOfferVertices t := by
  have h : e=(t.a,t.b) ∨ e=(t.b,t.c) ∨ e=(t.a,t.c) := by
    simpa [faceEdges,Offer.edges] using he
  rcases h with rfl|rfl|rfl <;> simp [effectiveOfferVertices]

theorem effective_offer_eq_edge_extra_vertex {e : Edge} {t s : Offer} {v : ℕ}
    (he₁ : e∈faceEdges t) (he₂ : e∈faceEdges s)
    (h₁ : v∈effectiveOfferVertices t) (h₂ : v∈effectiveOfferVertices s)
    (hv₁ : v≠e.1) (hv₂ : v≠e.2) : t=s := by
  have hNE : e.1≠e.2 := by
    have h : e=(t.a,t.b) ∨ e=(t.b,t.c) ∨ e=(t.a,t.c) := by
      simpa [faceEdges,Offer.edges] using he₁
    rcases h with rfl|rfl|rfl
    · exact t.ab.ne
    · exact t.bc.ne
    · exact (t.ab.trans t.bc).ne
  let U : Finset ℕ := {e.1,e.2,v}
  have hUC : U.card=3 := by
    unfold U
    rw [Finset.card_insert_of_not_mem,Finset.card_insert_of_not_mem,Finset.card_singleton]
    · simpa using hv₂.symm
    · simp [hNE,hv₁.symm]
  have hS (t' : Offer) (he : e∈faceEdges t') (hv : v∈effectiveOfferVertices t') :
      U=effectiveOfferVertices t' := by
    obtain ⟨ha,hb⟩ := effective_offer_edge_endpoints he
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [U,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact ha
      · exact hb
      · exact hv
    · rw [effective_offer_vertex_card,hUC]
  exact effective_offer_vertices_injective ((hS t he₁ h₁).symm.trans (hS s he₂ h₂))

def effectiveCoreDeletedOffers (T : Finset Offer) (e : Edge) (F : Finset Edge)
    (V : Finset ℕ) (B : Finset Offer) : Finset Offer :=
  T.filter (fun t => e∈faceEdges t ∧
    ((∃ f∈F,f∈faceEdges t) ∨ (∃ v∈V,v∈effectiveOfferVertices t) ∨ t∈B))

set_option maxHeartbeats 1250000 in
theorem effective_core_directed_row_defect
    (T : Finset Offer) (e : Edge) (F : Finset Edge) (V : Finset ℕ) (B : Finset Offer)
    (hF : e∉F) (hV₁ : e.1∉V) (hV₂ : e.2∉V) :
    (effectiveCoreDeletedOffers T e F V B).card≤F.card+V.card+B.card := by
  let R := fun f : Edge => T.filter (fun t=>e∈faceEdges t ∧ f∈faceEdges t)
  let S := fun v : ℕ => T.filter (fun t=>e∈faceEdges t ∧ v∈effectiveOfferVertices t)
  have hR (f : Edge) (hf : f∈F) : (R f).card≤1 := by
    apply Finset.card_le_one.mpr
    intro t ht s hs
    have htx := (Finset.mem_filter.mp ht).2
    have hsx := (Finset.mem_filter.mp hs).2
    have hne : e≠f := fun h=>hF (h.symm ▸ hf)
    exact offer_eq_of_two_edges hne htx.1 htx.2 hsx.1 hsx.2
  have hS (v : ℕ) (hv : v∈V) : (S v).card≤1 := by
    apply Finset.card_le_one.mpr
    intro t ht s hs
    have htx := (Finset.mem_filter.mp ht).2
    have hsx := (Finset.mem_filter.mp hs).2
    exact effective_offer_eq_edge_extra_vertex htx.1 hsx.1 htx.2 hsx.2
      (fun he=>hV₁ (he ▸ hv)) (fun he=>hV₂ (he ▸ hv))
  have hC : effectiveCoreDeletedOffers T e F V B⊆(F.biUnion R ∪ V.biUnion S)∪ B := by
    intro t ht
    obtain ⟨hTot,hE,he|hv|hb⟩ := Finset.mem_filter.mp ht
    · obtain ⟨f,hf,htf⟩ := he
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_filter.mpr ⟨hTot,hE,htf⟩⟩))
    · obtain ⟨v,hv,htv⟩ := hv
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨hTot,hE,htv⟩⟩))
    · exact Finset.mem_union_right _ hb
  have hCountR : (F.biUnion R).card≤F.card := by
    refine Finset.card_biUnion_le.trans ?_
    simpa using (Finset.sum_le_sum (s:=F) (fun f hf=>hR f hf))
  have hCountS : (V.biUnion S).card≤V.card := by
    refine Finset.card_biUnion_le.trans ?_
    simpa using (Finset.sum_le_sum (s:=V) (fun v hv=>hS v hv))
  exact (Finset.card_le_card hC).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hCountR hCountS)) _))

#print axioms effective_core_directed_row_defect
end
end JSP960.TrueFourCycle

