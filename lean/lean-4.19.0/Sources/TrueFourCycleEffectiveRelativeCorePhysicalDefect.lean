module

public import TrueFourCycleEffectiveRelativeCoreRowDefect
public import TrueFourCycleEffectiveRelativeCorePairedField
public import BookPrivateCavitySameMStaticTrueDegreeGateNativeForce
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical
noncomputable section

set_option maxHeartbeats 1100000 in
theorem effective_core_physical_defect (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (F : Finset Edge) (V : Finset ℕ) (B : Finset Offer) (e : CutEdge g) :
    let C := physicalCatalog g T hw
    let D := effectiveDirectedCoreCatalogue C (fun f => f.val∉F ∧ f.val.1∉V ∧ f.val.2∉V)
      (fun t => t.val∉B)
    ((C.offers e) \ (D.offers e)).card≤F.card+V.card+B.card := by
  intro C D
  let keep := fun f : CutEdge g => f.val∉F ∧ f.val.1∉V ∧ f.val.2∉V
  by_cases he : keep e
  · have hi (f : CutEdge g) (t : CutFace T) (ht : t∈C.offers f) : f.val∈faceEdges t.val :=
      (mem_physicalCatalog g T hw t f).mp ht
    have hMap : (((C.offers e) \ (D.offers e)).map ⟨Subtype.val,Subtype.val_injective⟩)⊆
        effectiveCoreDeletedOffers T e.val F V B := by
      intro t ht
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp ht
      obtain ⟨hOld,hNot⟩ := Finset.mem_sdiff.mp hq
      have hI := degree_gate_physical_catalog_incident g T hw e q hOld
      have hChild (f : CutEdge g) (hf : f.val∈faceEdges q.val) (hN : ¬keep f) :
          (∃ x∈F, x∈faceEdges q.val) ∨ (∃ u∈V, u∈effectiveOfferVertices q.val) := by
        by_cases hF : f.val∈F
        · exact Or.inl ⟨f.val,hF,hf⟩
        · have hV : f.val.1∈V ∨ f.val.2∈V := by
            by_cases hL : f.val.1∈V
            · exact Or.inl hL
            · exact Or.inr (by by_contra hR; exact hN ⟨hF,hL,hR⟩)
          obtain hL|hR := hV
          · exact Or.inr ⟨f.val.1,hL,(effective_offer_edge_endpoints hf).1⟩
          · exact Or.inr ⟨f.val.2,hR,(effective_offer_edge_endpoints hf).2⟩
      refine Finset.mem_filter.mpr ⟨q.property,hi e q hOld,?_⟩
      by_cases hB : q.val∈B
      · exact Or.inr (Or.inr hB)
      by_cases hL : keep (C.left e q)
      · have hR : ¬keep (C.right e q) := fun hR =>
          hNot ((effective_directed_core_catalogue_offer he q).mpr ⟨hOld,hB,hL,hR⟩)
        rcases hChild _ (hi _ q hI.2) hR with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases hChild _ (hi _ q hI.1) hL with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    have hCard := Finset.card_le_card hMap
    rw [Finset.card_map] at hCard
    exact hCard.trans (effective_core_directed_row_defect T e.val F V B he.1 he.2.1 he.2.2)
  · rw [show D.offers e=C.offers e from effective_directed_core_catalogue_removed he]
    simp

#print axioms effective_core_physical_defect
end
end JSP960.TrueFourCycle
